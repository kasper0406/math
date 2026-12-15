from clock_queues import FibHeap


def tree(g,seeds):
    a = list(seeds)
    line = [x for x,c in enumerate(a) if c is not None]
    for x in line:
        for y,w in g[x]:
            if a[y] is None:
                a[y] = a[x]+w
                line.append(y)
    return a


def repair(g,labels,st):
    st.fallback = True
    q = FibHeap(len(g))
    for x,c in enumerate(labels):
        if c is not None:
            q.offer(x,c)
    while q:
        t,x = q.pop()
        st.pops += 1
        for y,w in g[x]:
            if labels[y] is None or t+w < labels[y]:
                labels[y] = t+w
                q.offer(y,t+w)
