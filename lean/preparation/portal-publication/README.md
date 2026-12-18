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

## Source attribution

Authors: Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, Stéphan Thomassé

Location: arXiv:2612.27179v1, Conjecture 2 and the preceding paragraph, printed p. 2 (PDF p. 3). Definition 1 and the definition of strict hereditary classes, printed p. 1 (PDF p. 2).

Bourneuf, Crane, McKellips, Sullivan and Thomassé pose Conjecture 2. Definition 1 credits Alon, Basu, Jain, Kaplan, Łącki and Sullivan for clique aggregation. In the cited version, Theorem 4 establishes the bipartite analogue, and Theorem 11 gives a quasi-polynomial bound for all strict hereditary graph classes.

Previous manuscript commit: `1709ac1cd9b3e184a2bbb21f0244f65b853662f5`

## 中文题名

真遗传图类的多项式规模团聚合

## 中文题面

每个有限简单图的真遗传类都具有多项式规模的团聚合。具体而言，对每个这样的图类 $\mathcal C$ 和每个实数 $\varepsilon>0$，存在正整数 $A$ 和非负整数 $d$，使得 $\mathcal C$ 中每个有 $n$ 个顶点的图都存在一个大小至多为 $A(n+1)^d$ 的 $\varepsilon$-聚合族。

等价地，对每个有限简单图 $H$ 和每个实数 $\varepsilon>0$，都存在这样的 $A$ 和 $d$，使得这个上界对每个没有与 $H$ 同构的诱导子图且有 $n$ 个顶点的有限简单图都成立。

## 中文假设

图类若对取诱导子图封闭且在图同构下不变，则称为遗传图类。若它还排除了至少一个有限简单图，则称为真遗传图类。图 $G$ 的一个 $\varepsilon$-聚合族是一个有限的顶点集族 $\mathcal A$，其中每个成员 $X\subseteq V(G)$ 所诱导的子图 $G[X]$ 都至少有 $(1-\varepsilon)\binom{|X|}{2}$ 条边，并且 $G$ 的每个团 $K$ 都包含于 $\mathcal A$ 的某个成员 $X$ 中。聚合族的大小是 $|\mathcal A|$。边数不等式也适用于 $|X|=0$ 和 $|X|=1$。

## 中文来源说明

Romain Bourneuf、Alex Crane、Dylan McKellips、Blair D. Sullivan 和 Stéphan Thomassé，《Clique Aggregation in Hereditary Graph Classes》，arXiv:2612.27179v1（2026 年），正文第 2 页猜想 2、正文第 1 页定义 1。
