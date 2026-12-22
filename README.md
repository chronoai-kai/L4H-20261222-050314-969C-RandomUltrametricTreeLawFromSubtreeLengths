# The law of the subtree length sequence determines the law of a random ultrametric tree

## Original statement

Let $n\ge 3$. Draw a random reduced tree $T$ with $n$ leaves and positive edge lengths, that is a random finite tree with no vertex of degree two, and then a uniformly random order $Y_1,\dots,Y_n$ of its leaves, independently of $T$. Suppose that $T$ is ultrametric almost surely. If $T'$ is any random reduced tree with $n$ leaves and positive edge lengths, not assumed to be ultrametric, whose length sequence $(W_2,\dots,W_n)$ has the same law as the length sequence of $T$, then the isomorphism classes of $T$ and $T'$ have the same law.

## Source or original work

Fangyuan Lin, What random subtree lengths reveal about trees, arXiv version 1, opening of Section 1 and Theorem 5.1(b).

## Definitions and assumptions

$W_k$ is the total length of the smallest subtree containing $Y_1,\dots,Y_k$, so the law of $(W_2,\dots,W_n)$ is the mixture $\int L_T\,\pi(dT)$ of the length laws $L_T$ of fixed trees over the law $\pi$ of $T$. A tree with positive edge lengths is ultrametric when the distances of its leaves satisfy $d(i,j)\le\max\{d(i,k),d(j,k)\}$ for all leaves $i,j,k$, where $d(i,j)$ is the length of the path joining $i$ and $j$. An isomorphism is a bijection of the vertices that preserves adjacency and edge lengths. A random tree is a probability measure on weighted trees, measurable for the vertex count, the graph and the Borel structure on edge lengths, and the law of its isomorphism class is its restriction to the measurable sets of weighted trees that are closed under isomorphism. The law $\pi$ may vary continuously over edge lengths; no finite list of candidate trees is assumed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 1 opening and Section 1.1, the problem setting and Question 1.2

https://arxiv.org/pdf/2612.02091v1

Paper 6b29e964c2d5ca259e1da989 / 6 / s1-1

SHA-256: 03e4d8690a055c46b01784e97ad68a369a3f4f210f72d162da3ef2418eaf8396

Page 3, Section 1 opening, end of the second paragraph just before Section 1.1

We also solve a related question for random ultrametric trees: the distribution of the whole tree is determined by the distribution of its length sequence.
