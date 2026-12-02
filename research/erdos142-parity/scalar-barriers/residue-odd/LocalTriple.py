"""Finite replay of the exact-step and sharp-locality calculations."""
from Flanks import attach, build


def copies(sites, width, offsets):
    present = set(sites)
    return sum(x+a in present and x+width in present
               for x in sites for a in set(offsets))


if __name__ == "__main__":
    core = build(0)
    assert 171 not in core[0] and 171 in core[1]
    assert all((i in core[0]) == (i in core[1]) for i in range(3))
    for q in (*range(182, 202), 738, 1000):
        pair = attach(*core, q)
        def gap(hosts, k, offsets):
            return copies(hosts[0], k, offsets) - copies(hosts[1], k, offsets)
        assert [gap(pair, 2*d, [d]) for d in (1, 2, 3)] == [0, 0, -1]
        assert gap(pair, 3, [1, 2]) == -1
        k = q-7
        assert gap(pair, k, [3, k-3]) == gap(core, k, [3, k-3])-1
    print("Fixed-step and boundary identities agree at all replayed diameters.")
