"""Standard library only. Recompute from the archived per-run records."""
import csv,statistics as st,math,json,sys,itertools
from launch import root,logs

def corr(x,y):
    def ranks(v):
        a=sorted(v)
        return [a.index(t)+(a.count(t)-1)/2 for t in v]
    if len(set(x))==1 or len(set(y))==1:return float('nan')
    return st.correlation(ranks(x),ranks(y))

def load(stage):
    file=root/(stage+'.json')
    if '--from-logs' in sys.argv:
        rows=logs(stage)
        file.write_text(json.dumps(rows,allow_nan=False,indent=1)+'\n')
    return json.loads(file.read_text())

def summarize(name,g):
    assert all(not x['failed'] for x in g)
    groups={k:sorted([x for x in g if x['kind']==k],key=lambda t:t['seed']) for k in sorted({r['kind'] for r in g})}
    print(name,len(g),'fits')
    print('kind, rate, params, dev64, dev256, dev512, test, mean seconds, paired delta (phase minus other), 95% CI, wins, p')
    for k,b in groups.items():
        a=groups['phase']
        assert len(b)==8 and [r['seed'] for r in b]==[r['seed'] for r in a]
        diff=[x['test']-y['test'] for x,y in zip(a,b)]
        d=st.mean(diff)
        h=2.36462425*st.stdev(diff)/math.sqrt(8)
        p=sum(abs(sum(x*s for x,s in zip(diff,sign)))>=abs(sum(diff))-1e-12 for sign in itertools.product([-1,1],repeat=8))/256
        print(k,b[0]['peak'],b[0]['params'],*[round(st.mean(r[t] for r in b),6) for t in ('dev64','dev256','val','test','sec')],
              *[round(t,7) for t in (d,d-h,d+h)],sum(x<0 for x in diff),p)
    if 'diagnostics' not in g[0]:return
    print('kind, mean actual, fraction negative, abs under 1e-6, median window Spearman logit/slope/gain/magnitude/retention, mean abs errors logit/slope/zero')
    for k,b in groups.items():
        rows=[r['diagnostics'] for r in b]
        y=[v for r in rows for v in r['actual']]
        assert len(y)==8*64
        print(k,round(st.mean(y),6),round(st.mean(v<0 for v in y),4),sum(abs(v)<1e-6 for v in y),
            *[round(st.median(corr(r['actual'],r[m]) for r in rows),4) if m in rows[0] else '-' for m in ['logit','slope','gain','magnitude','retention']],
            *[round(st.mean(abs(a-z) for r in rows for a,z in zip(r['actual'],r[m])),6) for m in ('logit','slope')],
            round(st.mean(map(abs,y)),6))
def report():
    rec=load('final')
    rates=json.loads((root/'ext_rates.json').read_text())
    assert len({(r['kind'],r['seed'],r['peak']) for r in rec})==len(rec) and 48<=len(rec)<=96
    summarize('Primary',[r for r in rec if r['peak']==.006])
    summarize('Extended',[r for r in rec if r['peak']==rates[r['kind']]])
    if '--first' not in sys.argv:
        repeat=load('repeat')
        assert len(repeat)==40
        summarize('Replication',repeat)
        rows=json.loads((root/'all_development.json').read_text())+rec+repeat
        print('Total fits, updates, byte targets, summed seconds',len(rows),len(rows)*512,len(rows)*512*16*192,round(sum(r['sec'] for r in rows),2))
        with (root/'runs.csv').open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames='kind seed peak params dev64 dev256 sec failed first last val test'.split(),extrasaction='ignore',lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
if __name__=='__main__':report()
