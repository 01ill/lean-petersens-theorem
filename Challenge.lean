module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-
Every cubic bridgeless graph has a perfect matching
i.e.
If a graph has exactly three edges at each vertex (cubic/3-regular)
and every edge belongs to a cycle (bridgeless)
then it has a set of edges that touches every vertex exactly once
-/

/-
{V: Type*} - vertices can have any type
[Fintype V] - we look at finite graphs
[G : SimpleGraph V] - we assume a simple (undirected, no self-loops) + finite graph
[DecidableRel G.Adj] - lean can build finite neighbor set (i.e. can decide if G.Adj u v is true)
-/
public theorem petersen {V: Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha: G.IsRegularOfDegree 3)             /- assumption a: cubic graph -/
    (hb: ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) /- assumption b: bridgeless graph => no edge is a bridge -/
    /- conclusion: graph has perfect matching                         -/
    /- there exists subgraph M of G which is a perfect matching of G  -/
    : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  sorry
