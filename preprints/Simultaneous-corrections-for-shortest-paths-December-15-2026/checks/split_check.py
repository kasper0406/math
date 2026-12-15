"""Two consecutive markers distinguish neighboring classes in any ordered batch trace."""
from itertools import product, permutations

from gap_prefix import distances
from run_check import oracle


def example(letters,q):
    r = len(letters)
    n = 1+r+2*(q-1)
    edges = [(0,i+1,4*t+1) for i,t in enumerate(letters)]
    edges += [(0 if i == 1 else r+i-1,r+i,2) for i in range(1,2*q-1)]
    for g in (edges,edges+[(y,x,w) for x,y,w in edges]):
        d,a = distances(n,g)
        assert d == oracle(n,g,[0]+[None]*(n-1))
        block = [0]*n
        for b,row in enumerate(a.groups):
            for x in row:
                block[x] = b
        right = [block[r+2*j+2] for j in range(q-1)]
        assert all(block[r+2*j+1] < v for j,v in enumerate(right))
        decoded = tuple(sum(t<=block[i+1] for t in right) for i in range(r))
        assert decoded == letters


def main():
    for letters in product(range(4),repeat=5):
        example(letters,4)
    for letters in permutations(range(6)):
        example(letters,6)
    print("Decoded 1024 words and 720 permutations from groups in both orientations")
    # For q=4 and five payload vertices, count the possible words for a
    # fixed comparison leaf allowing one exceptional position.
    q,r = 4,5
    words = list(product(range(q),repeat=r))
    for template in words:
        count = sum(sum(x != y for x,y in zip(template,w)) <= 1 for w in words)
        assert count == 1+r*(q-1) <= 2**r*q
    print("Checked all 1024 radius-one error counts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
