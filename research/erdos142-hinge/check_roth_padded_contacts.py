"""Check padded covers and count records independently for the 26-site example."""

from itertools import product

from roth_joint_contacts import cover, maximum_contacts


def padded_baseline(N, known):
    pieces = []
    for t, c in known.items():
        while t <= N:
            pieces.append((t,c))
            if 2*t >= N:
                break
            t, c = 2*t+1, 2*c
    return cover(list(range(N+1)), pieces)[0]


def records(f, W):
    return {t for t in W if all(i*f[t] <= t*f[i] for i in range(1,t))}


def main():
    # OEIS A003002. Only the ranks through 19 and at 24 are supplied to the model.
    prefix = [0,1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8]
    known = dict(enumerate(prefix[1:], 1))
    known[24] = 10
    N = 26
    W = tuple(range(21,25))
    P = padded_baseline(N, known)
    options = []
    for tail in product((0,1), repeat=7):
        f = prefix.copy()
        for jump in tail:
            f.append(f[-1]+jump)
        if f[24] != 10 or any(f[i+j] > f[i]+f[j] for i in range(N+1)
                              for j in range(N+1-i)):
            continue
        if any(f[2*i+1] > 2*f[i] for i in range(1,(N+1)//2)):
            continue
        options.append((f,records(f,W)))
    singleton_counts = {}
    for b in (11,12):
        anchors = dict(known)
        anchors[N] = b
        opt, f, conflicts = maximum_contacts(P, anchors, W)
        valid = [(g,S) for g,S in options if g[N] >= b]
        assert conflicts == 0 and opt == max(len(S) for _, S in valid)
        assert (f, records(f,W)) in valid
        singleton_counts[b] = len(set().union(*(S for _,S in valid)))
        print(f"R(26) >= {b}: {singleton_counts[b]} individually possible sites, "
              f"at most {opt} simultaneously")
        assert (singleton_counts[b],opt) == {11:(4,2),12:(3,1)}[b]
    assert max(g[N] for g,S in options if len(S) >= 2) == 11
    print(f"{2**7} suffix profiles tested; {len(options)} meet the padded rank constraints.")


if __name__ == "__main__":
    main()
