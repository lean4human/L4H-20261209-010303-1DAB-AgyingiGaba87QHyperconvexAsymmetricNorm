# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Agyingi–Gaba Problem 8.7 on q-Hyperconvex Asymmetrically Normed Spaces

## Original statement

    Is every $q$-hyperconvex asymmetrically normed real vector space linearly isometric to a closed linear subspace of some $(\mathbb R^n,u_\infty)$ with $n$ finite? Equivalently, does there exist such a space outside this family? The space being classified may have arbitrary dimension.

## Source or original work

    Collins Amburo Agyingi and Yaé Ulrich Gaba, Smyth completeness and nonexpansive iteration in q-hyperconvex T₀-quasi-metric spaces, arXiv:2611.32417v2, 30 November 2026. §8, p. 18, Problem 8.7. The finite-radius intersection condition and the coordinate distance are in §2, equation (1) and Lemma 2.4.

## Definitions and assumptions

    An asymmetric norm $p\colon X\to[0,\infty)$ on a real vector space is subadditive, satisfies $p(ax)=ap(x)$ for $a\ge0$, and separates zero by $p(x)=p(-x)=0\Rightarrow x=0$. Use $d(x,y)=p(x-y)$. For any indexed family $(x_i,r_i,s_i)$ with $x_i\in X$ and finite nonnegative real radii $r_i,s_i$, $q$-hyperconvexity means that $d(x_i,x_j)\le r_i+s_j$ for all $i,j$ implies the existence of $z\in X$ with $d(x_i,z)\le r_i$ and $d(z,x_i)\le s_i$ for all $i$.
    
    On $\mathbb R^n$, $u_\infty(x,y)=\max\bigl(\{0\}\cup\{x_k-y_k:1\le k\le n\}\bigr)$. Take closedness in the symmetrized sup-norm topology, which agrees with the usual topology on $\mathbb R^n$. A linear isometry is a real-linear bijection onto the subspace preserving the asymmetric norm, or equivalently the directed distance.
