# Only public data from the pinned HF repository. No workspace data are needed.
import os, torch, time, sys, json, hashlib, urllib.request, pathlib, pyarrow.parquet as pq
print(torch.cuda.get_device_name(),torch.cuda.get_device_properties(0).total_memory,torch.__version__,torch.version.cuda,sys.version,flush=True)
start_phase=time.time()
rev='b08601e04326c79dfdd32d625aee71d232d685c3'
checks={'train':'c58d555a94ada0882d1e8c0b3dc7ba68e1c269da5ad9e7a057300245d130c4e8',
        'validation':'714a24a5de7459876f7cfdc64837e551dd7cde2a51f95b763ee083fff273e307',
        'test':'aca2f46735043bcfd0a44eca981d04627b9cdf74c4c9a04bf0856d04066f58fc'}
for part,digest in checks.items():
    src=f'https://huggingface.co/datasets/Salesforce/wikitext/resolve/{rev}/wikitext-2-raw-v1/{part}-00000-of-00001.parquet'
    path=pathlib.Path('wiki_'+part+'.parquet')
    if not path.exists():urllib.request.urlretrieve(src,path)
    raw='\n'.join(pq.read_table(path)['text'].to_pylist()).encode()
    assert hashlib.sha256(raw).hexdigest()==digest
    path.with_suffix('.txt').write_bytes(raw)
    print(part,len(raw),digest,flush=True)
