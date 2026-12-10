# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s conjectured recurrence for one-defect three-colourings (OEIS A229507)

## Original statement

    For each positive integer $n$, let $a(n)$ count the $n\times 5$ arrays with entries in $\{0,1,2\}$ that have exactly one monochromatic bond and introduce colours in the order $0,1,2$ on their first appearances when read row by row, from left to right within each row. A bond joins opposite corners of a contiguous $2\times 2$ block. Each block gives two bonds, and a bond is monochromatic when its endpoints have equal colours.
    
    Show that for every integer $n\ge 10$, the counts satisfy
    $$
    \begin{aligned}
    a(n)={}&30a(n-1)-225a(n-2)-540a(n-3)+8748a(n-4)\\
          &-9720a(n-5)-72900a(n-6)+174960a(n-7)-104976a(n-8).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229507 (bibkey hardin2013a229507). The first line of FORMULA gives the empirical recurrence. NAME and OFFSET specify the count and its indexing.

## Definitions and assumptions

    The same colour order applies across the whole array, and some colours may be unused. The only bonds are the diagonal and antidiagonal bonds inside the array, each counted once. The sequence starts at $n=1$. The recurrence is an equality in $\mathbb{Z}$.
