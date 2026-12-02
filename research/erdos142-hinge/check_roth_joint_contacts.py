"""Compare the optimizer with direct enumeration of monotone subadditive profiles."""

from itertools import product

from roth_joint_contacts import cover, maximum_contacts


def records(f, window):
    return sum(all(i*f[t] <= t*f[i] for i in range(1, t+1)) for t in window)


def is_profile(f):
    return all(f[i+j] <= f[i]+f[j] for i in range(len(f)) for j in range(len(f)-i))


def all_profiles(n):
    out = []
    for increments in product((0, 1), repeat=n-1):
        f = [0, 1]
        for jump in increments:
            f.append(f[-1]+jump)
        if is_profile(f):
            out.append(f)
    return out


def main():
    cases = 0
    for n in range(3, 9):
        family = all_profiles(n)
        windows = [range(1, n+1), range((n+1)//2, n), range(2, n+1, 2)]
        for base in family:
            dominated = [f for f in family if all(a <= b for a,b in zip(f,base))]
            for b in sorted({base[n], max(1,base[n]-1)}):
                for W in windows:
                    lower = {1:1, n:b}
                    opt, witness, conflicts = maximum_contacts(base, lower, W)
                    truth = max(records(f,W) for f in dominated if f[n] >= b)
                    assert opt == truth == records(witness,W)
                    assert witness in dominated and witness[n] >= b
                    if all(2*t >= n for t in W):
                        assert conflicts == 0
                    cases += 1

    p = cover(list(range(23)), [(3,2),(8,4),(20,9)])[0]
    for n in (17,19):
        assert maximum_contacts(p, {3:2,8:4,20:9,22:11}, [n])[0] == 1
    assert maximum_contacts(p, {3:2,8:4,20:9,22:11}, [17,19])[0] == 1
    assert maximum_contacts(p, {3:2,8:4,20:9,22:10}, [17,19])[0] == 2
    p = cover(list(range(13)), [(3,2)])[0]
    for n in (5,7):
        assert maximum_contacts(p,{12:8},[n])[0] == 1
    count, _, splits = maximum_contacts(p, {12:8}, [5,7])
    assert count == 1 and splits == 1
    print(f"{cases} exact comparisons with enumerated profiles, all passed.")
    print("At N=22 both isolated records allow 11, their joint sharp bound is 10.")
    print("At N=12 the mixed 5+7 cover removes a spurious two-record chain in one split.")


if __name__ == "__main__":
    main()
