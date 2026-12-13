from launch import *

def extended_rates(records):
    assert len(records)==60
    chosen={}
    for k in ['phase','selective','rope','dense','fixed','attention']:
        scores={}
        for rate in [.0015,.003,.006,.009,.012]:
            g=[r for r in records if r['kind']==k and r['peak']==rate]
            assert sorted(x['seed'] for x in g)==[610,611]
            scores[rate]=statistics.mean(r['val'] for r in g)
        print(k,scores)
        chosen[k]=min(scores,key=scores.get)
    return chosen

def final_runs(rates):
    settings()
    tr=read('train')
    dev=read('validation',256)
    test=read('test',512)
    records=[]
    for seed in range(620,628):
        trials=[(k,seed,r) for k in TYPES for r in sorted(set([.006,rates[k]]))]
        random.Random(seed+877).shuffle(trials)
        for args in trials:
            result=fit(*args,tr,dev,test,diagnostic)
            print('RECORD',json.dumps(result,allow_nan=False),flush=True)
            with open('phase_test.jsonl','a') as f:f.write(json.dumps(result,allow_nan=False)+'\n')
            records.append(result)
    return records
if __name__=='__main__':
    records=logs('dev')+logs('extend')
    rates=extended_rates(records)
    (root/'ext_rates.json').write_text(json.dumps(rates,indent=2)+'\n')
    (root/'all_development.json').write_text(json.dumps(records,indent=1)+'\n')
    core=Path(__file__).read_text().split("if __name__")[0].replace('from launch import *','')
    code=bundle(['model','train','diag'],core+f'heldout=final_runs({rates!r})')
    (root/'final_gpu.py').write_text(code)
    nb=json.loads((root/'study.ipynb').read_text())
    nb['cells'][0]['source']=['# Phase and task-aware response on WikiText-2 raw\n','Use a fresh CUDA runtime. The public dataset is verified by digest. This version includes the declared boundary extension and runs 60 development fits and up to 96 final fits, each for 512 updates. Colab can consume compute units. Release the runtime after downloading results.']
    nb['cells'][4]['source']=(core+"\nRATES=(.009,.012)\nextended=jobs('dev')\nrates=extended_rates(development+extended)\nprint(rates)").splitlines(True)
    nb['cells'][5]['source']=(read('diag')+"\nheldout=final_runs(rates)").splitlines(True)
    (root/'extended.ipynb').write_text(json.dumps(nb,indent=1)+'\n')
    nb['cells'][0]['source']=['# Phase and task-aware response on WikiText-2 raw\n',
        'Use a fresh CUDA runtime. The public dataset is verified by digest. No Drive mount is needed. This runs 60 development fits, 48 to 96 final fits, and 40 repeat fits. Each uses 512 updates. The primary comparison is fixed at .006. Training can consume compute units. Download the zip, then release the runtime.']
    export="""from google.colab import files
import zipfile
with zipfile.ZipFile('phase_results.zip','w',zipfile.ZIP_DEFLATED) as z:
    for key,rows in [('all_development',development+extended),('ext_rates',rates),
                     ('final',heldout),('repeat',replication)]:
        z.writestr(key+'.json',json.dumps(rows,allow_nan=False,indent=1)+'\\n')
files.download('phase_results.zip')
"""
    nb['cells'] = nb['cells'][:6]
    for name,body in [('repeat',read('repeat_gpu')),('export',export)]:
        nb['cells'].append(dict(cell_type='code',id=name,execution_count=None,
                                metadata={},outputs=[],source=body.splitlines(True)))
    (root/'study-full.ipynb').write_text(json.dumps(nb,indent=1)+'\n')
