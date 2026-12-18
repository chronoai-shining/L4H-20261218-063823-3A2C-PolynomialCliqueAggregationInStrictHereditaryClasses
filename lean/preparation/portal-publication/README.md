# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Polynomial Clique Aggregation in Strict Hereditary Graph Classes

## Original statement

    Every strict hereditary class of finite simple graphs is polynomially aggregating. That is, for every such class $\mathcal C$ and every real $\varepsilon>0$, there exist a positive integer $A$ and a nonnegative integer $d$ such that every $n$-vertex graph in $\mathcal C$ has an $\varepsilon$-aggregator of size at most $A(n+1)^d$.
    
    Equivalently, for every finite simple graph $H$ and every real $\varepsilon>0$, there are such $A$ and $d$ that work for every $n$-vertex finite simple graph with no induced subgraph isomorphic to $H$.

## Source or original work

    Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan and Stéphan Thomassé, Clique Aggregation in Hereditary Graph Classes, arXiv:2612.27179v1 (2026), Conjecture 2 on printed page 2 and Definition 1 on printed page 1.

## Definitions and assumptions

    A graph class is hereditary if it is closed under induced subgraphs and invariant under graph isomorphism. It is strict if it omits at least one finite simple graph. An $\varepsilon$-aggregator for $G$ is one finite family $\mathcal A$ of vertex sets $X\subseteq V(G)$ such that each induced subgraph $G[X]$ has at least $(1-\varepsilon)\binom{|X|}{2}$ edges and every clique $K$ of $G$ is contained in some $X\in\mathcal A$. Its size is $|\mathcal A|$. The edge inequality applies also to $|X|=0$ and $|X|=1$.
