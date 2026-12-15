"""Read raw binder types from lean4export independently of NanoDa's pretty-printer.
Optionally replace each main proof by its own statement, one at a time, in a private copy.
Python >= 3.11. Never writes to review.ndjson."""
import argparse, hashlib, json, re, subprocess, tempfile
from pathlib import Path
from array import array

here=Path(__file__).resolve().parent
targets=['WLCert.sharp_rs_transfer','Review.accurate_threshold','Review.lower_witness']
def require(p,m):
    if not p: raise RuntimeError(m)
def digest(file):
    with file.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()

def read_types(inp):
    names={0:''}
    found={}
    axioms=[]
    offsets=array('Q')
    pos=0
    expr=re.compile(br'"ie":(\d+)')
    with inp.open('rb') as f:
        for line in f:
            start=pos
            pos+=len(line)
            if b'"ie":' in line:
                i=int(expr.search(line)[1])
                require(i==len(offsets),'unordered expression index')
                offsets.append(start)
            elif b'"in":' in line:
                n=json.loads(line)
                x=n.get('str') or n['num']
                p=names[x['pre']]
                names[n['in']]=(p+'.' if p else '')+str(x.get('str',x.get('i')))
            elif b'"thm":' in line or b'"axiom":' in line:
                n=json.loads(line)
                if 'axiom' in n:
                    axioms.append(names[n['axiom']['name']])
                if 'thm' in n:
                    name=names[n['thm']['name']]
                    if name in targets:
                        require(name not in found,'duplicate theorem')
                        found[name]=(n,start,pos)
        require(set(found)==set(targets),'missing selected theorem')
        require(sorted(axioms)==sorted(['Quot.sound','Classical.choice','propext']),'unexpected axiom set')
        print("Raw declarations. Expressions", len(offsets), "axioms", axioms, flush=True)
        def node(i):
            f.seek(offsets[i])
            return json.loads(f.readline())
        def term(i,vs):
            e=node(i)
            if 'const' in e:return names[e['const']['name']]
            if 'bvar' in e:return vs[-1-e['bvar']]
            if 'natVal' in e:return e['natVal']
            if 'app' in e:
                args=[]
                while 'app' in e:
                    args.append(term(e['app']['arg'],vs))
                    i=e['app']['fn']
                    e=node(i)
                return '('+' '.join([term(i,vs)]+args[::-1])+')'
            raise ValueError(e)
        def head(i):
            e=node(i)
            while 'app' in e:
                e=node(e['app']['fn'])
            return names[e['const']['name']]
        prefix=None
        for key in targets:
            th=found[key][0]['thm']
            i=th['type']
            vs=[]; ds=[]
            print(key,'type',i,'proof',th['value'])
            while 'forallE' in node(i):
                pi=node(i)['forallE']
                name=names[pi['name']]
                tp=term(pi['type'],vs)
                print(' ',name,':',tp)
                ds.append(tp)
                vs.append(name)
                i=pi['body']
            print('  conclusion head',head(i))
            expected=['r','hr','S','hS','k','hk']
            if key!=targets[0]:expected+=['t','ht']
            if key==targets[2]:expected+=['hlt']
            require(vs==expected,'binder names')
            require(ds[0]==ds[4]=='Nat' and ds[2]=='(Finset Nat)','data binder types')
            def le(bound,x):
                return f'(LE.le Nat instLENat (OfNat.ofNat Nat {bound} (instOfNatNat {bound})) {x})'
            require(ds[1]==le(2,'r') and ds[5]==le(1,'k'),'bound r or k')
            require(ds[3]=='(LE.le (Finset Nat) (Preorder.toLE (Finset Nat) (PartialOrder.toPreorder (Finset Nat) (Finset.instPartialOrder Nat))) S (Finset.range r))','subset condition')
            if key==targets[2]:require(ds[8]=='(LT.lt Nat instLTNat t (Review.cutoff r S k))','witness cutoff')
            if prefix is None:prefix=ds[:6]
            require(prefix==ds[:6],'parameter types differ')
            require(head(i)==['IsLeast','Iff','Exists'][targets.index(key)],'wrong result shape')
            if key!=targets[0]:require(ds[6]=='Nat' and ds[7]==le(1,'t'),'dimension t')
    return found

def positive(inp,nd):
    cfg=json.loads((here/'nanoda.json').read_text(encoding='utf8'))
    cfg.update(pp_declars=[],pp_to_stdout=True,export_file_path=str(inp))
    with tempfile.TemporaryDirectory() as d:
        conf=Path(d)/'nanoda.json'
        conf.write_text(json.dumps(cfg),encoding='utf8')
        res=subprocess.run([str(nd),str(conf)],capture_output=True,timeout=300)
        msg=(res.stdout+res.stderr).decode('utf8','replace').strip()
        print('Original',msg,'exit',res.returncode,flush=True)
        require(res.returncode==0 and re.search(r'Checked [1-9][0-9]* declarations with no errors',msg),'original proof did not pass')
def negative(inp,nd,found):
    cfg=json.loads((here/'nanoda.json').read_text(encoding='utf8'))
    cfg.update(pp_declars=[],pp_to_stdout=True)
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        bad=tmp/'control.ndjson'
        conf=tmp/'nanoda.json'
        cfg['export_file_path']=str(bad)
        conf.write_text(json.dumps(cfg),encoding='utf8')
        b=inp.read_bytes()
        for name in targets:
            n,start,end=found[name]
            th=n['thm']
            require(th['value']!=th['type'],'no mutation')
            th['value']=th['type']
            with bad.open('wb') as f:
                f.write(b[:start])
                f.write(json.dumps(n,separators=(',',':')).encode()+b'\n')
                f.write(b[end:])
            res=subprocess.run([str(nd),str(conf)],capture_output=True,timeout=300)
            msg=(res.stdout+res.stderr).decode('utf8','replace').strip()
            print('Control',name,'exit',res.returncode,msg[:525],flush=True)
            require(res.returncode!=0 and 'assertion failed: self.def_eq(u, v)' in msg,'missing expected type failure')
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--work',type=Path,default=here.parent)
    a.add_argument('--nanoda',type=Path)
    a.add_argument('--check',action='store_true')
    
    a.add_argument('--negative',action='store_true')
    opt=a.parse_args()
    path=opt.work.resolve()/'review.ndjson'
    before=digest(path)
    print('Input SHA256',before)

    found=read_types(path)
    nd=opt.nanoda or path.parent/'nanoda/target/release/nanoda_bin.exe'
    if opt.check or opt.negative:positive(path,nd)
    if opt.negative:
        negative(path,nd,found)
    require(before==digest(path),'changed original export')
    print('PASS. Original export unchanged.')
