"""Bundle only the public-data experiment sources for Colab CLI or notebook."""
from pathlib import Path
import json,sys,statistics
root=Path(__file__).parent
def read(n):return (root/(n+'.py')).read_text()
def bundle(names,last):return '\n'.join([read(n) for n in names]+[last,''])
def logs(n):
    if not (root/(n+'.log')).exists():
        if n in ('dev','extend'):
            rows=json.loads((root/'all_development.json').read_text())
            return [r for r in rows if (r['peak']>.006)==(n=='extend')]
        return json.loads((root/(n+'.json')).read_text())
    rows=[json.loads(t[7:]) for t in (root/(n+'.log')).read_text().splitlines() if t.startswith('RECORD ')]
    return rows
def choose(records):
    assert len(records)==36
    chosen={}
    for k in ['phase','selective','rope','dense','fixed','attention']:
        scores={}
        for rate in [.0015,.003,.006]:
            g=[r for r in records if r['kind']==k and r['peak']==rate]
            assert sorted(x['seed'] for x in g)==[610,611]
            scores[rate]=statistics.mean(r['val'] for r in g)
        print(k,scores)
        chosen[k]=min(scores,key=scores.get)
    return chosen
if __name__=='__main__':
    dev=bundle(['model','train'],"development=jobs('dev')")
    if sys.argv[1]=='dev':
        (root/'dev_gpu.py').write_text(dev)
    elif sys.argv[1]=='test':
        records=logs('dev')
        rates=choose(records)
        print('Locked',rates)
        (root/'development.json').write_text(json.dumps(records,indent=1)+'\n')
        (root/'rates.json').write_text(json.dumps(rates,indent=1)+'\n')
        test=bundle(['model','train','diag'],f"heldout=jobs('test',{rates!r},diagnostic)")
        (root/'test_gpu.py').write_text(test)
    elif sys.argv[1]=='notebook':
        def code(text):return dict(cell_type='code',execution_count=None,outputs=[],metadata={},source=text.splitlines(True))
        intro='''# Phase and task-aware response on WikiText-2 raw

Use a fresh CUDA runtime. All inputs are fetched from the public pinned revision and checked locally in the runtime. No Drive mount is needed. The full study runs 84 fits, 512 steps each. A runtime may consume compute units. The last cell downloads the measured records. Release the runtime when finished.'''
        cells=[dict(cell_type='markdown',metadata={},source=intro.splitlines(True)),code(read('setup_gpu')),
              code(bundle(['model','check'],'')),code(dev),
              code('def choose(records):'+read('launch').split('def choose(records):',1)[1].split('if __name__')[0]+"\nrates=choose(development)\nprint(rates)"),
              code(read('diag')+"\nheldout=jobs('test',rates,diagnostic)"),
              code("from google.colab import files\nfor s in ('dev','test'):files.download('phase_'+s+'.jsonl')")]
        for j,c in enumerate(cells):c['id']='study-'+str(j)
        (root/'study.ipynb').write_text(json.dumps(dict(cells=cells,metadata={'accelerator':'GPU','kernelspec':{'name':'python3','display_name':'Python 3'}},nbformat=4,nbformat_minor=5),indent=1)+'\n')
