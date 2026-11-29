module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
/-
1. "We show that any bridgeless cubic graph G satisfies Tutte's condition"

2. Let S subseteq V(G) be given and consider an odd componenent C of G-S

3. Since G is cubic, the degress (in G) of the vertices in C sum to an odd number

4. but only an even part of this sum arises from edges of C.

5. So G has an odd number of S-C edges

6. and therefore has at least 3 such edges (since G has no bridge)

7. The total number of edges between S and G-S thus is at least 3q(G-S)

8. But it is also at most 3|S|, because G is cubic

9. Hence q(G-S) <= |S|, as required
-/


/- Vertices of component C of G-S -/
private def compVerts {V : Type*} {G : SimpleGraph V} {S : Set V}
    (C: ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

/- Vertices of component C of G-S are not in S -/
/- i.e. if v in C then v not in S -/
private lemma vertex_in_C_not_in_S {V : Type*} {G : SimpleGraph V} {S : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) {v : V}
    (hv : v ∈ compVerts C)
    : v ∉ S := by
  obtain ⟨x, hx, rfl⟩ := hv
  have h := x.2
  simp at h
  exact h

/- Any edge leaving a vertex of C stays in C or goes to S -/
/- i.e. if v in C, vw in E, w notin S, then w in C -/
private lemma neighbor_outside_S_in_C {V : Type*} {G : SimpleGraph V} {S : Set V}
    (C: ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent) {v w : V}
    (hv : v ∈ compVerts C)
    (hvw : G.Adj v w)
    (hw : w ∉ S)
    : w ∈ compVerts C := by
  obtain ⟨⟨v, hv'⟩, hvc, rfl⟩ := hv
  have hw' : w ∈ ((⊤ : G.Subgraph).deleteVerts S).verts := by simp[hw]
  refine ⟨⟨w, hw'⟩, ?_, rfl⟩
  apply C.mem_supp_of_adj_mem_supp hvc
  have hv'' : v ∉ S := by simpa using hv'
  simp [hv'']
  simp [hw]
  simp [hvw]

/- Split each dg(v) into neighbors inside C ("edges of C") + neighbors in S ("edges of S-C") -/
private lemma degree_split_C_and_S {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V}
    (C: ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
    [DecidableEq V] [DecidablePred (· ∈ compVerts C)] [DecidablePred (· ∈ S)]
    {v : V} (hv : v ∈ compVerts C)
    : G.degree v = (G.neighborFinset v ∩ (compVerts C).toFinset).card + (G.neighborFinset v ∩ S.toFinset).card := by
  have hunion : G.neighborFinset v = (G.neighborFinset v ∩ (compVerts C).toFinset) ∪ (G.neighborFinset v ∩ S.toFinset) := by
    ext w
    simp
    constructor
    · intro hvw
      by_cases hw : w ∈ S
      · right
        exact ⟨hvw, hw⟩
      · left
        have hwC : w ∈ compVerts C := neighbor_outside_S_in_C C hv hvw hw
        exact ⟨hvw, hwC⟩
    · intro h
      rcases h with ⟨hvw, _⟩ | ⟨hvw, _⟩
      · exact hvw
      · exact hvw
  have hdisjoint : Disjoint (G.neighborFinset v ∩ (compVerts C).toFinset) (G.neighborFinset v ∩ S.toFinset) := by
    rw [Finset.disjoint_left]
    intro w hwC hwS
    simp at hwC hwS
    apply vertex_in_C_not_in_S C hwC.2
    have s := hwS.2
    exact s
  rw [← Finset.card_union_of_disjoint hdisjoint]
  rw [← hunion]
  rw [G.card_neighborFinset_eq_degree]

private lemma sum_degrees_in_C_is_odd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V}
    (ha : G.IsRegularOfDegree 3)
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
    [DecidablePred (· ∈ compVerts C)]
    (hC : C ∈ ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents)
    : Odd (∑ v ∈ (compVerts C).toFinset, G.degree v) := by
  simp only [ha.degree_eq, Finset.sum_const, smul_eq_mul]
  have haA := Set.ncard_image_of_injective C.supp Subtype.val_injective
  have haB := Set.ncard_eq_toFinset_card' (compVerts C)
  apply Odd.mul
  · rw [← haB]
    rw [compVerts, haA]
    exact hC
  · decide

/- 4b. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   "but only an even part of this sum arises from edges of C."
   For any vertex subset A ⊆ V (used with A = V(C)), the sum of internal degrees
   equals 2|E(G[A])| by the Handshaking Lemma on the induced subgraph G[A], so it is even. -/
private lemma sum_internal_degrees_is_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (A : Finset V) :
    Even (∑ v ∈ A, (G.neighborFinset v ∩ A).card) := by
  classical
  let H := G.induce (A : Set V)
  have hdeg : ∀ v : A, (G.neighborFinset v.1 ∩ A).card = H.degree v := by
    intro v
    rw [← H.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (H.neighborFinset v) Subtype.val_injective]
    congr 1
    ext w
    simp [H, and_comm]
  have hsum : ∑ v ∈ A, (G.neighborFinset v ∩ A).card = ∑ v : A, H.degree v := by
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun v _ => hdeg v
  rw [hsum]
  have hhand : ∑ v : A, H.degree v = 2 * H.edgeFinset.card := by
    convert H.sum_degrees_eq_twice_card_edges
  rw [hhand]
  exact even_two_mul _

/- 5. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   Number of S–C edges (edges of G with one endpoint in C and one in S).
   Since V(C) and S are disjoint, each S–C edge is counted exactly once at its endpoint in C. -/
private def edges_S_C {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V}
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
    [DecidableEq V] [DecidablePred (· ∈ compVerts C)] [DecidablePred (· ∈ S)] : ℕ :=
  ∑ v ∈ (compVerts C).toFinset, (G.neighborFinset v ∩ S.toFinset).card

/- 5. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   "So G has an odd number of S–C edges," -/
private lemma edges_S_C_is_odd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V}
    (ha : G.IsRegularOfDegree 3)
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
    [DecidableEq V] [DecidablePred (· ∈ compVerts C)] [DecidablePred (· ∈ S)]
    (hC : C ∈ ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents) :
    Odd (edges_S_C G C) := by
  have htotal : Odd (∑ v ∈ (compVerts C).toFinset, G.degree v) :=
    sum_degrees_in_C_is_odd G ha C hC
  have hsplit : ∑ v ∈ (compVerts C).toFinset, G.degree v =
      (∑ v ∈ (compVerts C).toFinset, (G.neighborFinset v ∩ (compVerts C).toFinset).card) +
      edges_S_C G C := by
    rw [edges_S_C, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact degree_split_C_and_S G C (Set.mem_toFinset.mp hv)
  have heven : Even (∑ v ∈ (compVerts C).toFinset,
      (G.neighborFinset v ∩ (compVerts C).toFinset).card) :=
    sum_internal_degrees_is_even G (compVerts C).toFinset
  rw [hsplit] at htotal
  obtain ⟨a, ha'⟩ := heven
  obtain ⟨b, hb'⟩ := htotal
  refine ⟨b - a, ?_⟩
  omega

/- 6a. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   If there were exactly one S–C edge, deleting it would disconnect C from S,
   so that edge would be a bridge — contradicting that G is bridgeless. -/
private lemma edges_S_C_ne_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V}
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
    [DecidableEq V] [DecidablePred (· ∈ compVerts C)] [DecidablePred (· ∈ S)] :
    edges_S_C G C ≠ 1 := by
  intro hone
  have hne0 : ∑ v ∈ (compVerts C).toFinset, (G.neighborFinset v ∩ S.toFinset).card ≠ 0 := by
    rw [← edges_S_C, hone]
    exact Nat.one_ne_zero
  obtain ⟨v₀, hv₀C_fin, hv₀_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hv₀C : v₀ ∈ compVerts C := Set.mem_toFinset.mp hv₀C_fin
  obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv₀_ne0)
  have hv₀w₀ : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp (Finset.mem_inter.mp hw₀_mem).1
  have hw₀S : w₀ ∈ S := Set.mem_toFinset.mp (Finset.mem_inter.mp hw₀_mem).2
  -- Show (v₀, w₀) is the unique edge from compVerts C to S
  have hunique : ∀ v w, v ∈ compVerts C → w ∈ S → G.Adj v w → v = v₀ ∧ w = w₀ := by
    intro v w hvC hwS hvw
    have hvC_fin : v ∈ (compVerts C).toFinset := Set.mem_toFinset.mpr hvC
    have hw_mem : w ∈ G.neighborFinset v ∩ S.toFinset :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, Set.mem_toFinset.mpr hwS⟩
    have hv_pos : 1 ≤ (G.neighborFinset v ∩ S.toFinset).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    have hv₀_pos : 1 ≤ (G.neighborFinset v₀ ∩ S.toFinset).card := Nat.pos_of_ne_zero hv₀_ne0
    have hv_eq : v = v₀ := by
      by_contra hne
      have hsub : ({v, v₀} : Finset V) ⊆ (compVerts C).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_ge := Finset.sum_le_sum_of_subset (f := fun x => (G.neighborFinset x ∩ S.toFinset).card) hsub
      rw [Finset.sum_pair hne] at hsum_ge
      change _ ≤ edges_S_C G C at hsum_ge
      omega
    subst hv_eq
    have hcard_le : (G.neighborFinset v ∩ S.toFinset).card ≤ 1 := by
      have hle := Finset.single_le_sum
        (f := fun x => (G.neighborFinset x ∩ S.toFinset).card)
        (fun _ _ => Nat.zero_le _) hv₀C_fin
      change _ ≤ edges_S_C G C at hle
      omega
    exact ⟨rfl, Finset.card_le_one.mp hcard_le w hw_mem w₀ hw₀_mem⟩
  -- Any walk in G - {s(v₀, w₀)} starting in C stays inside C
  have htrap : ∀ {a b : V}, (G.deleteEdges {s(v₀, w₀)}).Walk a b →
      a ∈ compVerts C → b ∈ compVerts C := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a x b hadj p ih =>
      intro haC
      have hax : G.Adj a x := hadj.1
      have hne_edge : s(a, x) ≠ s(v₀, w₀) := (SimpleGraph.deleteEdges_adj.mp hadj).2
      have hx_notS : x ∉ S := by
        intro hxS
        obtain ⟨rfl, rfl⟩ := hunique a x haC hxS hax
        exact hne_edge rfl
      exact ih (neighbor_outside_S_in_C C haC hax hx_notS)
  -- Therefore s(v₀, w₀) is a bridge in G, contradicting hb
  have hbridge : G.IsBridge s(v₀, w₀) := by
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    exact vertex_in_C_not_in_S C (htrap p hv₀C) hw₀S
  exact hb s(v₀, w₀) hv₀w₀ hbridge

/- 6b. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   "and therefore has at least 3 such edges (since G has no bridge)." -/
private lemma at_least_three_S_C_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V}
    (ha : G.IsRegularOfDegree 3)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
    [DecidableEq V] [DecidablePred (· ∈ compVerts C)] [DecidablePred (· ∈ S)]
    (hC : C ∈ ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents) :
    3 ≤ edges_S_C G C := by
  have hodd := edges_S_C_is_odd G ha C hC
  have hne1 := edges_S_C_ne_one G hb C
  obtain ⟨k, hk⟩ := hodd
  omega

/- 7. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   "The total number of edges between S and G - S" -/
private def edges_S_to_rest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [DecidableEq V] [DecidablePred (· ∈ S)] [DecidablePred (· ∈ Sᶜ)] : ℕ :=
  ∑ v ∈ Sᶜ.toFinset, (G.neighborFinset v ∩ S.toFinset).card

/- 7. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   "The total number of edges between S and G - S thus is at least 3q(G - S)." -/
private lemma total_edges_lower_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : G.IsRegularOfDegree 3)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (S : Set V)
    [DecidableEq V] [DecidablePred (· ∈ S)] [DecidablePred (· ∈ Sᶜ)] :
    3 * ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ edges_S_to_rest G S := by
  classical
  let oddComps : Finset ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent :=
    ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.toFinset
  have hcard : ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard = oddComps.card :=
    Set.ncard_eq_toFinset_card' _
  rw [hcard]
  have hsum_ge : 3 * oddComps.card ≤ ∑ C ∈ oddComps, edges_S_C G C := by
    calc 3 * oddComps.card
        = ∑ _C ∈ oddComps, 3 := by simp [mul_comm]
      _ ≤ ∑ C ∈ oddComps, edges_S_C G C := by
          refine Finset.sum_le_sum fun C hC => ?_
          exact at_least_three_S_C_edges G ha hb C (Set.mem_toFinset.mp hC)
  have hdisj : Set.PairwiseDisjoint (↑oddComps : Set ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent)
      (fun C => (compVerts C).toFinset) := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Set.disjoint_toFinset]
    exact Set.disjoint_image_of_injective Subtype.val_injective
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ hne)
  have hbiUnion : ∑ C ∈ oddComps, edges_S_C G C =
      ∑ v ∈ oddComps.biUnion (fun C => (compVerts C).toFinset),
        (G.neighborFinset v ∩ S.toFinset).card := by
    rw [Finset.sum_biUnion hdisj]
    rfl
  have hsub : oddComps.biUnion (fun C => (compVerts C).toFinset) ⊆ Sᶜ.toFinset := by
    intro v hv
    simp only [Finset.mem_biUnion, Set.mem_toFinset] at hv ⊢
    obtain ⟨C, _, hvC⟩ := hv
    exact vertex_in_C_not_in_S C hvC
  calc 3 * oddComps.card
      ≤ ∑ C ∈ oddComps, edges_S_C G C := hsum_ge
    _ = ∑ v ∈ oddComps.biUnion (fun C => (compVerts C).toFinset),
          (G.neighborFinset v ∩ S.toFinset).card := hbiUnion
    _ ≤ edges_S_to_rest G S := Finset.sum_le_sum_of_subset hsub

/- 8. Diestel Ch. 2, Cor. 2.2.2 (p. 45):
   "But it is also at most 3|S|, because G is cubic." -/
private lemma total_edges_upper_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : G.IsRegularOfDegree 3)
    (S : Set V)
    [DecidableEq V] [DecidablePred (· ∈ S)] [DecidablePred (· ∈ Sᶜ)] :
    edges_S_to_rest G S ≤ 3 * S.ncard := by
  have hcard : S.ncard = S.toFinset.card := Set.ncard_eq_toFinset_card' S
  rw [hcard, edges_S_to_rest]
  have hrewrite :
      ∑ v ∈ Sᶜ.toFinset, (G.neighborFinset v ∩ S.toFinset).card =
      ∑ s ∈ S.toFinset, (G.neighborFinset s ∩ Sᶜ.toFinset).card := by
    have h1 : ∀ v ∈ Sᶜ.toFinset,
        (G.neighborFinset v ∩ S.toFinset).card =
        ∑ s ∈ S.toFinset, if G.Adj v s then 1 else 0 := by
      intro v _
      rw [← Finset.card_filter]
      congr 1
      ext s
      simp [and_comm]
    have h2 : ∀ s ∈ S.toFinset,
        (G.neighborFinset s ∩ Sᶜ.toFinset).card =
        ∑ v ∈ Sᶜ.toFinset, if G.Adj v s then 1 else 0 := by
      intro s _
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
  rw [hrewrite]
  calc ∑ s ∈ S.toFinset, (G.neighborFinset s ∩ Sᶜ.toFinset).card
      ≤ ∑ s ∈ S.toFinset, G.degree s := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
    _ = 3 * S.toFinset.card := by
        simp only [ha.degree_eq, Finset.sum_const, smul_eq_mul, mul_comm]

public theorem petersen {V: Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha: G.IsRegularOfDegree 3)             /- assumption a: cubic graph -/
    (hb: ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)   /- assumption b: bridgeless graph => no edge is a bridge -/
    /- conclusion: graph has perfect matching                         -/
    /- there exists subgraph M of G which is a perfect matching of G  -/
    : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [SimpleGraph.tutte] /- 1. -/
  intro S
  simp only [SimpleGraph.IsTutteViolator, not_lt]
  /- 9. Combine S7 (3q(G-S) ≤ |E(S, G-S)|) and S8 (|E(S, G-S)| ≤ 3|S|) to get q(G-S) ≤ |S|. -/
  classical
  have hlow := total_edges_lower_bound G ha hb S
  have hhigh := total_edges_upper_bound G ha S
  omega
