module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
public import Solution.Defs

@[expose] public section

/-!
## Proof of `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex`

We formalize the elementary proof of Georgakopoulos & Sprüssel (2009),
*On 3-coloured tournaments* (`arXiv:0904.1967`), proving Theorem 3.1 (every vertex of a
minimal counterexample to the 3-colour Sands–Sauer–Woodrow conjecture is incident with
edges of all three colours), which immediately implies Theorem 1.1
(Galeana-Sánchez & Rojas-Monroy 2005).
-/

namespace SandsSauerWoodrow.TwoColoursAtEachVertexProof

open SandsSauerWoodrow

section BasicDefs

variable {V : Type*}

/-- Monochromatic reachability in a fixed colour `i`. -/
def MonoReach (G : Digraph V) (c : V → V → Fin 3) (i : Fin 3) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) u v

/-- Monochromatic reachability in colour `i` staying inside a vertex subset `S`. -/
def MonoReachOn (G : Digraph V) (c : V → V → Fin 3) (S : Finset V) (i : Fin 3) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.Adj a b ∧ c a b = i) u v

/-- Monochromatic domination staying inside a vertex subset `S`. -/
def DominatesOn (G : Digraph V) (c : V → V → Fin 3) (S : Finset V) (u v : V) : Prop :=
  ∃ i, MonoReachOn G c S i u v

lemma monoReachOn_mono {G : Digraph V} {c : V → V → Fin 3} {S T : Finset V} (hST : S ⊆ T)
    {i : Fin 3} {u v : V} (h : MonoReachOn G c S i u v) : MonoReachOn G c T i u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hST hbc.1, hST hbc.2.1, hbc.2.2⟩

lemma dominatesOn_mono {G : Digraph V} {c : V → V → Fin 3} {S T : Finset V} (hST : S ⊆ T)
    {u v : V} (h : DominatesOn G c S u v) : DominatesOn G c T u v :=
  let ⟨i, hi⟩ := h; ⟨i, monoReachOn_mono hST hi⟩

lemma monoReachOn_to_monoReach {G : Digraph V} {c : V → V → Fin 3} {S : Finset V}
    {i : Fin 3} {u v : V} (h : MonoReachOn G c S i u v) : MonoReach G c i u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih hbc.2.2

lemma dominatesOn_to_monoReachable {G : Digraph V} {c : V → V → Fin 3} {S : Finset V}
    {u v : V} (h : DominatesOn G c S u v) : MonoReachable G c u v :=
  let ⟨i, hi⟩ := h; ⟨i, monoReachOn_to_monoReach hi⟩

lemma monoReach_iff_monoReachOn_univ [Fintype V] {G : Digraph V} {c : V → V → Fin 3}
    {i : Fin 3} {u v : V} : MonoReach G c i u v ↔ MonoReachOn G c Finset.univ i u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ⟨Finset.mem_univ _, Finset.mem_univ _, hbc⟩
  · exact monoReachOn_to_monoReach

lemma monoReachable_iff_dominatesOn_univ [Fintype V] {G : Digraph V} {c : V → V → Fin 3}
    {u v : V} : MonoReachable G c u v ↔ DominatesOn G c Finset.univ u v := by
  simp only [MonoReachable, DominatesOn, MonoReachOn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, monoReach_iff_monoReachOn_univ.mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, monoReach_iff_monoReachOn_univ.mpr hi⟩

lemma monoReach_refl (G : Digraph V) (c : V → V → Fin 3) (i : Fin 3) (u : V) :
    MonoReach G c i u u :=
  Relation.ReflTransGen.refl

lemma monoReach_single {G : Digraph V} {c : V → V → Fin 3} {i : Fin 3} {u v : V}
    (hadj : G.Adj u v) (hcol : c u v = i) : MonoReach G c i u v :=
  Relation.ReflTransGen.single ⟨hadj, hcol⟩

lemma monoReach_trans {G : Digraph V} {c : V → V → Fin 3} {i : Fin 3} {u v w : V}
    (h1 : MonoReach G c i u v) (h2 : MonoReach G c i v w) : MonoReach G c i u w :=
  Relation.ReflTransGen.trans h1 h2

lemma monoReachable_refl (G : Digraph V) (c : V → V → Fin 3) (u : V) :
    MonoReachable G c u u :=
  ⟨0, Relation.ReflTransGen.refl⟩

lemma monoReachable_of_adj {G : Digraph V} {c : V → V → Fin 3} {u v : V} (h : G.Adj u v) :
    MonoReachable G c u v :=
  ⟨c u v, monoReach_single h rfl⟩

lemma adj_of_not_monoReachable {G : Digraph V} {c : V → V → Fin 3} (hG : G.IsTournament)
    {u v : V} (h : ¬ MonoReachable G c u v) : G.Adj v u := by
  have hne : u ≠ v := by
    rintro rfl
    exact h (monoReachable_refl G c u)
  have hnot : ¬ G.Adj u v := fun hadj ↦ h (monoReachable_of_adj hadj)
  exact (hG.2 v u hne.symm).mpr hnot

/-- First edge of a non-trivial monochromatic path. -/
lemma monoReach_first_edge {G : Digraph V} {c : V → V → Fin 3} {i : Fin 3} {u v : V}
    (h : MonoReach G c i u v) (hne : u ≠ v) :
    ∃ w, G.Adj u w ∧ c u w = i ∧ MonoReach G c i w v := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact absurd heq hne
  | inr hstep =>
    obtain ⟨w, ⟨hadj, hcol⟩, hrest⟩ := hstep
    exact ⟨w, hadj, hcol, hrest⟩

/-- Last edge of a non-trivial monochromatic path. -/
lemma monoReach_last_edge {G : Digraph V} {c : V → V → Fin 3} {i : Fin 3} {u v : V}
    (h : MonoReach G c i u v) (hne : u ≠ v) :
    ∃ w, MonoReach G c i u w ∧ G.Adj w v ∧ c w v = i := by
  cases Relation.ReflTransGen.cases_tail h with
  | inl heq => exact absurd heq.symm hne
  | inr hstep =>
    obtain ⟨w, hrest, ⟨hadj, hcol⟩⟩ := hstep
    exact ⟨w, hrest, hadj, hcol⟩

/-- Last edge of a non-trivial monochromatic path staying inside `S`. -/
lemma monoReachOn_last_edge {G : Digraph V} {c : V → V → Fin 3} {S : Finset V} {i : Fin 3}
    {u v : V} (h : MonoReachOn G c S i u v) (hne : u ≠ v) :
    ∃ w ∈ S, MonoReachOn G c S i u w ∧ G.Adj w v ∧ c w v = i := by
  cases Relation.ReflTransGen.cases_tail h with
  | inl heq => exact absurd heq.symm hne
  | inr hstep =>
    obtain ⟨w, hrest, ⟨hwS, _, hadj, hcol⟩⟩ := hstep
    exact ⟨w, hwS, hrest, hadj, hcol⟩

/-- Any path starting in `P` and ending outside `P` must cross an edge from `P` to `¬ P`. -/
lemma path_crossing {R : V → V → Prop} {P : V → Prop} {u v : V}
    (h : Relation.ReflTransGen R u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b, Relation.ReflTransGen R u a ∧ R a b ∧ Relation.ReflTransGen R b v ∧ P a ∧ ¬ P b := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c hab hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hab, hbc, Relation.ReflTransGen.refl, hb, hv⟩
    · obtain ⟨x, y, hux, hxy, hyb, hx, hy⟩ := ih hb
      exact ⟨x, y, hux, hxy, Relation.ReflTransGen.tail hyb hbc, hx, hy⟩

/-- Helper to produce the third distinct colour in `Fin 3`. -/
lemma third_colour {r b : Fin 3} (hrb : r ≠ b) :
    ∃ g : Fin 3, g ≠ r ∧ g ≠ b ∧ ∀ x : Fin 3, x = r ∨ x = b ∨ x = g := by
  fin_cases r <;> fin_cases b <;> simp_all
  · exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩
  · exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩
  · exact ⟨2, by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩
  · exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩
  · exact ⟨1, by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩
  · exact ⟨0, by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩

/-- Reversed digraph and colouring. -/
def revDigraph (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

def revCol (c : V → V → Fin 3) : V → V → Fin 3 := fun u v ↦ c v u

lemma rev_isTournament {G : Digraph V} (hG : G.IsTournament) : (revDigraph G).IsTournament :=
  ⟨hG.1, fun u v hne ↦ hG.2 v u hne.symm⟩

lemma rev_not_rainbow {G : Digraph V} {c : V → V → Fin 3} (hcyc : ¬ HasRainbowTriangle G c) :
    ¬ HasRainbowTriangle (revDigraph G) (revCol c) := by
  rintro ⟨x, y, z, hxy, hyz, hzx, h1, h2, h3, hc1, hc2, hc3⟩
  exact hcyc ⟨x, z, y, hzx.symm, hyz.symm, hxy.symm, h3, h2, h1, hc2.symm, hc1.symm, hc3.symm⟩

lemma monoReach_rev {G : Digraph V} {c : V → V → Fin 3} {i : Fin 3} {u v : V} :
    MonoReach (revDigraph G) (revCol c) i u v ↔ MonoReach G c i v u := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih

lemma monoReachOn_rev {G : Digraph V} {c : V → V → Fin 3} {S : Finset V} {i : Fin 3} {u v : V} :
    MonoReachOn (revDigraph G) (revCol c) S i u v ↔ MonoReachOn G c S i v u := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2⟩ ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2⟩ ih

lemma monoReachable_rev {G : Digraph V} {c : V → V → Fin 3} {u v : V} :
    MonoReachable (revDigraph G) (revCol c) u v ↔ MonoReachable G c v u :=
  exists_congr fun _ ↦ monoReach_rev

lemma dominatesOn_rev {G : Digraph V} {c : V → V → Fin 3} {S : Finset V} {u v : V} :
    DominatesOn (revDigraph G) (revCol c) S u v ↔ DominatesOn G c S v u :=
  exists_congr fun _ ↦ monoReachOn_rev

end BasicDefs

/-! ### Modular arithmetic on `Fin N` -/

section FinCycleArith

/-- Forward modular distance on `Fin N`. -/
def cdist {N : ℕ} (i j : Fin N) : ℕ := (j.val + N - i.val) % N

/-- `k` lies on the closed forward arc `iCj` of the Hamilton cycle. -/
def inArc {N : ℕ} (i j k : Fin N) : Prop := cdist i k ≤ cdist i j

instance {N : ℕ} (i j k : Fin N) : Decidable (inArc i j k) :=
  inferInstanceAs (Decidable (cdist i k ≤ cdist i j))

lemma cdist_self {N : ℕ} (i : Fin N) : cdist i i = 0 := by
  simp only [cdist]
  have hi : i.val < N := i.isLt
  have h1 : i.val + N - i.val = N := by omega
  rw [h1, Nat.mod_self]

lemma cdist_lt {N : ℕ} (hN : 0 < N) (i j : Fin N) : cdist i j < N :=
  Nat.mod_lt _ hN

lemma cdist_eq_ite {N : ℕ} (i j : Fin N) :
    cdist i j = if i.val ≤ j.val then j.val - i.val else j.val + N - i.val := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [cdist]
  split_ifs with h
  · have : j.val + N - i.val = N + (j.val - i.val) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cdist_eq_zero {N : ℕ} {i j : Fin N} : cdist i j = 0 ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [cdist_eq_ite, Fin.ext_iff]
  split_ifs <;> omega

lemma val_one_fin {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (1 : Fin N).val = 1 := by
  have hlt : 1 < N := by omega
  change 1 % N = 1
  exact Nat.mod_eq_of_lt hlt

lemma val_add_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    (i + 1 : Fin N).val = if i.val + 1 < N then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, val_one_fin hN]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = N := by omega
    rw [this, Nat.mod_self]

lemma val_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    (i - 1 : Fin N).val = if i.val = 0 then N - 1 else i.val - 1 := by
  have hi := i.isLt
  rw [Fin.val_sub, val_one_fin hN]
  split_ifs with h
  · rw [h]
    have : N - 1 + 0 = N - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have : N - 1 + i.val = N + (i.val - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma val_neg_fin {N : ℕ} [NeZero N] (i : Fin N) :
    (-i : Fin N).val = if i.val = 0 then 0 else N - i.val := by
  by_cases h : i.val = 0
  · have hi0 : i = 0 := Fin.ext h
    simp [hi0]
  · have hi0 : i ≠ 0 := fun h0 ↦ h (congrArg Fin.val h0)
    simp [Fin.val_neg, hi0, h]

lemma cdist_eq_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i j : Fin N) :
    cdist i j = N - 1 ↔ j = i - 1 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [cdist_eq_ite, Fin.ext_iff, val_sub_one hN i]
  split_ifs <;> omega

lemma cdist_pred_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) {i k : Fin N} (hki : k ≠ i) :
    cdist i (k - 1) = cdist i k - 1 := by
  have hi := i.isLt
  have hk := k.isLt
  have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
  rw [cdist_eq_ite, cdist_eq_ite, val_sub_one hN k]
  split_ifs <;> omega

lemma cdist_pred_lt {N : ℕ} [NeZero N] (hN : 2 ≤ N) {i k : Fin N} (hki : k ≠ i) :
    cdist i (k - 1) < cdist i k := by
  have hpos : 0 < cdist i k := Nat.pos_of_ne_zero (mt cdist_eq_zero.mp hki.symm)
  rw [cdist_pred_eq hN hki]
  omega

lemma cdist_add_of_inArc {N : ℕ} {i j k : Fin N} (h : inArc i j k) :
    cdist i k + cdist k j = cdist i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [inArc] at h
  rw [cdist_eq_ite i k, cdist_eq_ite i j] at h ⊢
  rw [cdist_eq_ite k j]
  split_ifs at h ⊢ <;> omega

lemma cdist_neg_eq {N : ℕ} [NeZero N] (i j : Fin N) :
    cdist (-j) (-i) = cdist i j := by
  have hi := i.isLt
  have hj := j.isLt
  rw [cdist_eq_ite (-j) (-i), cdist_eq_ite i j, val_neg_fin j, val_neg_fin i]
  split_ifs <;> omega

lemma inArc_neg_iff {N : ℕ} [NeZero N] (i j k : Fin N) :
    inArc (-j) (-i) (-k) ↔ inArc i j k := by
  simp only [inArc, cdist_neg_eq]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  rw [cdist_eq_ite k j, cdist_eq_ite i j, cdist_eq_ite i k]
  split_ifs <;> omega

lemma inArc_self_left {N : ℕ} (i j : Fin N) : inArc i j i := by
  simp [inArc, cdist_self]

lemma inArc_self_right {N : ℕ} (i j : Fin N) : inArc i j j :=
  le_rfl

lemma inArc_trans {N : ℕ} {i j k l : Fin N} (hk : inArc i j k) (hl : inArc i k l) :
    inArc i j l :=
  le_trans hl hk

lemma inArc_pred {N : ℕ} [NeZero N] (hN : 2 ≤ N) {i j k : Fin N}
    (hk : inArc i j k) (hki : k ≠ i) : inArc i j (k - 1) :=
  le_trans (le_of_lt (cdist_pred_lt hN hki)) hk

lemma neg_neg_fin {N : ℕ} [NeZero N] (i : Fin N) : -(-i : Fin N) = i := by
  apply Fin.ext
  have hi := i.isLt
  rw [val_neg_fin, val_neg_fin]
  split_ifs <;> omega

/-- Negation equivalence on `Fin N`. -/
def negFinEquiv (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun i := -i
  invFun i := -i
  left_inv := neg_neg_fin
  right_inv := neg_neg_fin

end FinCycleArith

/-! ### Minimal counterexamples and Lemma 2.1 (Hamilton cycle) -/

section MinCE

variable {V : Type*}

/-- A minimal counterexample to the 3-colour Sands–Sauer–Woodrow conjecture. -/
structure IsMinCE [Fintype V] (G : Digraph V) (c : V → V → Fin 3) : Prop where
  nonempty : Nonempty V
  tour : G.IsTournament
  no_rainbow : ¬ HasRainbowTriangle G c
  no_king : ¬ ∃ v, ∀ w, MonoReachable G c v w
  min : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    ∃ v ∈ S, ∀ w ∈ S, DominatesOn G c S v w

/-- A Hamilton cycle with the Shen (1988) / Lemma 2.1 property. -/
structure HamCycle (G : Digraph V) (c : V → V → Fin 3) where
  N : ℕ
  hN : 2 ≤ N
  neZero : NeZero N
  e : Fin N ≃ V
  adj_succ : ∀ i : Fin N, G.Adj (e i) (e (i + 1))
  not_dom_pred : ∀ i : Fin N, ¬ MonoReachable G c (e (i + 1)) (e i)
  dom_of_ne_pred : ∀ i j : Fin N, j ≠ i - 1 → MonoReachable G c (e i) (e j)

attribute [instance] HamCycle.neZero

/-- The vertex set of the closed forward arc `iCj` along `C`. -/
def HamCycle.arc [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    (i j : Fin C.N) : Finset V :=
  Finset.univ.filter (fun v ↦ inArc i j (C.e.symm v))

lemma HamCycle.mem_arc_iff [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    {i j : Fin C.N} {v : V} : v ∈ C.arc i j ↔ inArc i j (C.e.symm v) := by
  simp [HamCycle.arc]

lemma HamCycle.mem_arc_e_iff [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    {i j k : Fin C.N} : C.e k ∈ C.arc i j ↔ inArc i j k := by
  simp [HamCycle.arc]

/-- Lemma 2.1 (Shen 1988; Georgakopoulos–Sprüssel 2009):
Every minimal counterexample has a directed Hamilton cycle `C` such that each vertex
dominates every vertex except its predecessor on `C`. -/
lemma exists_hamCycle [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → Fin 3}
    (h : IsMinCE G c) : Nonempty (HamCycle G c) := by
  classical
  -- Step 1: Any injective cycle where each vertex fails to dominate its predecessor must cover all of V.
  have cycle_covers_all : ∀ (k : ℕ) [NeZero k] (p : Fin k → V),
      2 ≤ k → Function.Injective p →
      (∀ i : Fin k, ¬ MonoReachable G c (p (i + 1)) (p i)) →
      Finset.univ.image p = Finset.univ := by
    intro k hk_nz p hk2 hinj hndom
    by_contra hne
    have hnonempty : (Finset.univ.image p).Nonempty :=
      ⟨p ⟨0, by omega⟩, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
    obtain ⟨v, hv, hdom⟩ := h.min _ hnonempty hne
    rw [Finset.mem_image] at hv
    obtain ⟨i, -, rfl⟩ := hv
    have hpred_mem : p (i - 1) ∈ Finset.univ.image p :=
      Finset.mem_image_of_mem p (Finset.mem_univ _)
    have h1 := dominatesOn_to_monoReachable (hdom (p (i - 1)) hpred_mem)
    have h2 := hndom (i - 1)
    rw [sub_add_cancel] at h2
    exact h2 h1
  -- Step 2: Construct such a cycle by following `v ↦ non-dominated vertex`.
  have hnext : ∀ v : V, ∃ w : V, ¬ MonoReachable G c v w := by
    intro v
    by_contra hall
    push Not at hall
    exact h.no_king ⟨v, hall⟩
  choose f hf using hnext
  have v0 : V := h.nonempty.some
  let seq : ℕ → V := fun n ↦ f^[n] v0
  -- Find a repeat in `seq` via pigeonhole.
  have hrep : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    have hni : ¬ Function.Injective (fun n : Fin (Fintype.card V + 1) ↦ seq n.val) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hni
    push Not at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a.val, b.val, hlt, hab⟩
    · exact ⟨b.val, a.val, hgt, hab.symm⟩
  -- Minimize `b - a` among repeats so the cycle is simple (injective).
  let Pdiff (d : ℕ) : Prop := 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d)
  have hPdiff : ∃ d, Pdiff d := by
    obtain ⟨a, b, hab, heq⟩ := hrep
    exact ⟨b - a, by omega, a, by rwa [Nat.add_sub_of_le (le_of_lt hab)]⟩
  let k := Nat.find hPdiff
  have hk_spec : Pdiff k := Nat.find_spec hPdiff
  have hk_pos : 0 < k := hk_spec.1
  obtain ⟨a0, ha0⟩ := hk_spec.2
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1] at ha0
    have : seq (a0 + 1) = f (seq a0) := Function.iterate_succ_apply' f a0 v0
    rw [this] at ha0
    exact hf (seq a0) (ha0 ▸ monoReachable_refl G c (seq a0))
  have hk_nz : NeZero k := ⟨by omega⟩
  -- Define the cycle `p : Fin k → V` in the forward direction of edges.
  let p : Fin k → V := fun i ↦ seq (a0 + (k - 1 - i.val))
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun hv ↦ hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hd_pos : 0 < j.val - i.val := by omega
      have hd_lt : j.val - i.val < k := by omega
      have hmin := Nat.find_min hPdiff hd_lt
      apply hmin
      refine ⟨hd_pos, a0 + (k - 1 - j.val), ?_⟩
      have heq_idx : a0 + (k - 1 - j.val) + (j.val - i.val) = a0 + (k - 1 - i.val) := by omega
      rw [heq_idx]
      exact hij.symm
    · have hd_pos : 0 < i.val - j.val := by omega
      have hd_lt : i.val - j.val < k := by omega
      have hmin := Nat.find_min hPdiff hd_lt
      apply hmin
      refine ⟨hd_pos, a0 + (k - 1 - i.val), ?_⟩
      have heq_idx : a0 + (k - 1 - i.val) + (i.val - j.val) = a0 + (k - 1 - j.val) := by omega
      rw [heq_idx]
      exact hij
  have hp_ndom : ∀ i : Fin k, ¬ MonoReachable G c (p (i + 1)) (p i) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1 : Fin k).val = if i.val + 1 < k then i.val + 1 else 0 :=
      val_add_one hk2 i
    by_cases hlt : i.val + 1 < k
    · have hsucc' : (i + 1 : Fin k).val = i.val + 1 := by simp [hsucc, hlt]
      simp only [p, hsucc']
      have hidx : a0 + (k - 1 - i.val) = (a0 + (k - 1 - (i.val + 1))) + 1 := by omega
      rw [hidx]
      have hstep : seq ((a0 + (k - 1 - (i.val + 1))) + 1) = f (seq (a0 + (k - 1 - (i.val + 1)))) :=
        Function.iterate_succ_apply' f _ v0
      rw [hstep]
      exact hf _
    · have hi_last : i.val = k - 1 := by omega
      have hsucc' : (i + 1 : Fin k).val = 0 := by simp [hsucc, hlt]
      simp only [p, hsucc', hi_last, Nat.sub_self, add_zero, Nat.sub_zero]
      rw [ha0]
      have hidx : a0 + k = (a0 + (k - 1)) + 1 := by omega
      rw [hidx]
      have hstep : seq ((a0 + (k - 1)) + 1) = f (seq (a0 + (k - 1))) :=
        Function.iterate_succ_apply' f _ v0
      rw [hstep]
      exact hf _
  have hp_cov : Finset.univ.image p = Finset.univ := cycle_covers_all k p hk2 hp_inj hp_ndom
  have hp_surj : Function.Surjective p := by
    intro v
    have hv : v ∈ Finset.univ.image p := by rw [hp_cov]; exact Finset.mem_univ v
    rw [Finset.mem_image] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact ⟨i, rfl⟩
  let e : Fin k ≃ V := Equiv.ofBijective p ⟨hp_inj, hp_surj⟩
  -- Step 3: Show every non-predecessor pair is dominated.
  have hdom_ne : ∀ i j : Fin k, j ≠ i - 1 → MonoReachable G c (e i) (e j) := by
    intro i j hne
    by_contra hnd
    have hij : i ≠ j := by
      rintro rfl
      exact hnd (monoReachable_refl G c (e i))
    let d := cdist i j
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (mt cdist_eq_zero.mp hij)
    have hd_lt : d < k - 1 := by
      have h1 : d < k := cdist_lt hk_pos i j
      have h2 : d ≠ k - 1 := fun heq ↦ hne ((cdist_eq_sub_one hk2 i j).mp heq)
      omega
    have hd_nz : NeZero (d + 1) := ⟨by omega⟩
    let q : Fin (d + 1) → V := fun t ↦ e (i + ⟨t.val, by omega⟩)
    have hq_inj : Function.Injective q := by
      intro t1 t2 ht
      have h1 := e.injective ht
      have h2 : (⟨t1.val, by omega⟩ : Fin k) = ⟨t2.val, by omega⟩ := add_left_cancel h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hq_ndom : ∀ t : Fin (d + 1), ¬ MonoReachable G c (q (t + 1)) (q t) := by
      intro t
      have ht := t.isLt
      have hts : (t + 1 : Fin (d + 1)).val = if t.val + 1 < d + 1 then t.val + 1 else 0 :=
        val_add_one (by omega) t
      by_cases hlt : t.val + 1 < d + 1
      · have hts' : (t + 1 : Fin (d + 1)).val = t.val + 1 := by simp [hts, hlt]
        simp only [q, hts']
        have hstep : i + (⟨t.val + 1, by omega⟩ : Fin k) = (i + ⟨t.val, by omega⟩) + 1 := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_add, val_one_fin hk2]
          dsimp only
          rw [Fin.val_add]
          dsimp only
          rw [Nat.mod_add_mod, add_assoc]
        rw [hstep]
        exact hp_ndom _
      · have ht_last : t.val = d := by omega
        have hts' : (t + 1 : Fin (d + 1)).val = 0 := by simp [hts, hlt]
        simp only [q, hts', ht_last]
        have hzero : i + (⟨0, hk_pos⟩ : Fin k) = i := by
          apply Fin.ext
          rw [Fin.val_add]
          simp [Nat.mod_eq_of_lt i.isLt]
        have hlast : i + (⟨d, by omega⟩ : Fin k) = j := by
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          have hd_def : d = if i.val ≤ j.val then j.val - i.val else j.val + k - i.val :=
            cdist_eq_ite i j
          have hi := i.isLt
          have hj := j.isLt
          rw [hd_def]
          split_ifs with hle
          · have : i.val + (j.val - i.val) = j.val := by omega
            rw [this, Nat.mod_eq_of_lt hj]
          · have : i.val + (j.val + k - i.val) = k + j.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        rw [hzero, hlast]
        exact hnd
    have hq_cov := cycle_covers_all (d + 1) q (by omega) hq_inj hq_ndom
    have hcard : (Finset.univ.image q).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
    rw [hq_cov, Finset.card_univ] at hcard
    have hcardV : Fintype.card V = k := (Fintype.card_congr e).symm.trans (Fintype.card_fin k)
    omega
  exact ⟨⟨k, hk2, hk_nz, e,
    fun i ↦ adj_of_not_monoReachable h.tour (hp_ndom i), hp_ndom, hdom_ne⟩⟩

/-- Lemma 2.3 (Georgakopoulos–Sprüssel 2009):
In a minimal counterexample, every proper nonempty subtournament has a vertex
dominated by every vertex in that subtournament. -/
lemma exists_dominated_in_proper [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → Fin 3}
    (h : IsMinCE G c) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ w ∈ S, ∀ v ∈ S, DominatesOn G c S v w := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hne hproper
    by_cases h1 : n ≤ 1
    · obtain ⟨x, hx⟩ := hne
      have hS : S = {x} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨hx, fun y hy ↦ ?_⟩
        by_contra hyx
        have hle := Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        rw [Finset.card_pair (Ne.symm hyx)] at hle
        omega
      refine ⟨x, hx, fun v hv ↦ ?_⟩
      rw [hS, Finset.mem_singleton] at hv
      subst hv
      exact ⟨0, Relation.ReflTransGen.refl⟩
    · obtain ⟨x1, hx1, hdom1⟩ := h.min S hne hproper
      let S' := S.erase x1
      have hS'card : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hx1, hn]
      have hS'ne : S'.Nonempty := by
        rw [← Finset.card_pos, hS'card]; omega
      have hS'proper : S' ≠ Finset.univ := by
        intro heq
        have : x1 ∈ S' := by rw [heq]; exact Finset.mem_univ x1
        exact (Finset.notMem_erase x1 S) this
      obtain ⟨w, hw, hdomw⟩ := ih (n - 1) (by omega) S' hS'card hS'ne hS'proper
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      refine ⟨w, hwS, fun v hv ↦ ?_⟩
      by_cases hvx : v = x1
      · subst hvx
        exact hdom1 w hwS
      · exact dominatesOn_mono (Finset.erase_subset x1 S) (hdomw v (Finset.mem_erase.mpr ⟨hvx, hv⟩))

/-- Reversing all edges preserves `IsMinCE`. -/
lemma IsMinCE.rev [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → Fin 3}
    (h : IsMinCE G c) : IsMinCE (revDigraph G) (revCol c) where
  nonempty := h.nonempty
  tour := rev_isTournament h.tour
  no_rainbow := rev_not_rainbow h.no_rainbow
  no_king := by
    obtain ⟨C⟩ := exists_hamCycle h
    rintro ⟨v, hv⟩
    let i := C.e.symm v
    have h1 : MonoReachable G c (C.e (i + 1)) v := monoReachable_rev.mp (hv (C.e (i + 1)))
    have hv_eq : v = C.e i := (C.e.apply_symm_apply v).symm
    rw [hv_eq] at h1
    exact C.not_dom_pred i h1
  min := by
    intro S hne hproper
    obtain ⟨w, hw, hdom⟩ := exists_dominated_in_proper h S hne hproper
    exact ⟨w, hw, fun v hv ↦ dominatesOn_rev.mpr (hdom v hv)⟩

/-- Reversed Hamilton cycle on `(revDigraph G, revCol c)`. -/
def HamCycle.rev {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c) :
    HamCycle (revDigraph G) (revCol c) where
  N := C.N
  hN := C.hN
  neZero := C.neZero
  e := (negFinEquiv C.N).trans C.e
  adj_succ := by
    intro i
    change G.Adj (C.e (-(i + 1))) (C.e (-i))
    have h1 : -i = -(i + 1) + 1 := by abel
    rw [h1]
    exact C.adj_succ (-(i + 1))
  not_dom_pred := by
    intro i hdom
    have hdom' : MonoReachable G c (C.e (-i)) (C.e (-(i + 1))) := monoReachable_rev.mp hdom
    have h1 : -i = -(i + 1) + 1 := by abel
    rw [h1] at hdom'
    exact C.not_dom_pred (-(i + 1)) hdom'
  dom_of_ne_pred := by
    intro i j hne
    change MonoReachable (revDigraph G) (revCol c) (C.e (-i)) (C.e (-j))
    rw [monoReachable_rev]
    apply C.dom_of_ne_pred (-j) (-i)
    intro heq
    apply hne
    have h1 : -i + 1 = -j := by
      have := congrArg (· + 1) heq
      simpa using this
    have h2 : j = -(-j) := (neg_neg j).symm
    rw [h2, ← h1]
    abel

lemma HamCycle.rev_e_symm {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c) (v : V) :
    C.rev.e.symm v = -(C.e.symm v) := rfl

lemma HamCycle.rev_e {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c) (i : Fin C.rev.N) :
    C.rev.e i = C.e (-i) := rfl

/-- Lemma 2.5 (Georgakopoulos–Sprüssel 2009):
For every `i, j` with `j ≠ i - 1`, `e i` dominates `e j` inside the subpath `iCj`. -/
lemma HamCycle.dom_in_arc [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (h : IsMinCE G c)
    (C : HamCycle G c) {i j : Fin C.N} (hne : j ≠ i - 1) :
    DominatesOn G c (C.arc i j) (C.e i) (C.e j) := by
  have hnonempty : (C.arc i j).Nonempty := ⟨C.e i, C.mem_arc_e_iff.mpr (inArc_self_left i j)⟩
  have hproper : C.arc i j ≠ Finset.univ := by
    intro heq
    have hmem : C.e (i - 1) ∈ C.arc i j := by rw [heq]; exact Finset.mem_univ _
    rw [C.mem_arc_e_iff] at hmem
    have h1 : cdist i (i - 1) = C.N - 1 := (cdist_eq_sub_one C.hN i (i - 1)).mpr rfl
    have h2 : cdist i j < C.N := cdist_lt (by omega) i j
    have h3 : cdist i j ≠ C.N - 1 := fun h4 ↦ hne ((cdist_eq_sub_one C.hN i j).mp h4)
    simp only [inArc] at hmem
    omega
  obtain ⟨v, hv, hdom⟩ := h.min (C.arc i j) hnonempty hproper
  let k := C.e.symm v
  have hv_eq : v = C.e k := (C.e.apply_symm_apply v).symm
  have hk_in : inArc i j k := C.mem_arc_iff.mp hv
  have hki : k = i := by
    by_contra hne_ki
    have hpred_mem : C.e (k - 1) ∈ C.arc i j := C.mem_arc_e_iff.mpr (inArc_pred C.hN hk_in hne_ki)
    have h1 := dominatesOn_to_monoReachable (hdom (C.e (k - 1)) hpred_mem)
    rw [hv_eq] at h1
    have h2 := C.not_dom_pred (k - 1)
    rw [sub_add_cancel] at h2
    exact h2 h1
  have hve : v = C.e i := by rw [hv_eq, hki]
  rw [← hve]
  exact hdom (C.e j) (C.mem_arc_e_iff.mpr (inArc_self_right i j))

/-- Proposition 2.4 (incoming case): No vertex has all incoming edges of the same colour. -/
lemma no_monochromatic_in [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (h : IsMinCE G c)
    (C : HamCycle G c) (x : V) (r : Fin 3) :
    ¬ (∀ y, G.Adj y x → c y x = r) := by
  classical
  intro hall_in
  let ix := C.e.symm x
  have hx_eq : C.e ix = x := C.e.apply_symm_apply x
  let D' : Finset V := Finset.univ.filter (fun v ↦ v ≠ x ∧ ¬ (G.Adj x v ∧ c x v = r))
  have hpred_adj : G.Adj (C.e (ix - 1)) x := by
    have := C.adj_succ (ix - 1)
    rwa [sub_add_cancel, hx_eq] at this
  have hpred_ne : C.e (ix - 1) ≠ x := by
    rintro heq
    rw [heq] at hpred_adj
    exact h.tour.1 x hpred_adj
  have hpred_mem : C.e (ix - 1) ∈ D' := by
    simp only [D', Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hpred_ne, fun hxr ↦ ?_⟩
    exact (h.tour.2 x (C.e (ix - 1)) hpred_ne.symm).mp hxr.1 hpred_adj
  have hD'ne : D'.Nonempty := ⟨C.e (ix - 1), hpred_mem⟩
  have hD'proper : D' ≠ Finset.univ := by
    intro heq
    have hx_mem : x ∈ D' := by rw [heq]; exact Finset.mem_univ x
    simp [D'] at hx_mem
  obtain ⟨y, hyD', hdomy⟩ := h.min D' hD'ne hD'proper
  have hy_spec : y ≠ x ∧ ¬ (G.Adj x y ∧ c x y = r) := by
    simpa [D'] using hyD'
  have hnot_yr : ¬ MonoReach G c r y x := by
    intro hyx
    apply h.no_king
    refine ⟨y, fun w ↦ ?_⟩
    by_cases hw : w ∈ D'
    · exact dominatesOn_to_monoReachable (hdomy w hw)
    · by_cases hwx : w = x
      · exact ⟨r, hwx ▸ hyx⟩
      · have h1 : G.Adj x w ∧ c x w = r := by
          by_contra hnot
          exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hnot⟩)
        exact ⟨r, monoReach_trans hyx (monoReach_single h1.1 h1.2)⟩
  have hxy_adj : G.Adj x y := by
    by_contra hnot
    have hyx : G.Adj y x := (h.tour.2 y x hy_spec.1).mpr hnot
    exact hnot_yr (monoReach_single hyx (hall_in y hyx))
  let b := c x y
  have hrb : r ≠ b := fun heq ↦ hy_spec.2 ⟨hxy_adj, heq.symm⟩
  obtain ⟨g, hgr, hgb, hcol3⟩ := third_colour hrb
  obtain ⟨col, hP⟩ := hdomy (C.e (ix - 1)) hpred_mem
  have hcol_ne_r : col ≠ r := by
    intro hcr
    rw [hcr] at hP
    have h1 : MonoReach G c r y (C.e (ix - 1)) := monoReachOn_to_monoReach hP
    exact hnot_yr (monoReach_trans h1 (monoReach_single hpred_adj (hall_in _ hpred_adj)))
  have hcol_ne_b : col ≠ b := by
    intro hcb
    rw [hcb] at hP
    have h1 : MonoReach G c b y (C.e (ix - 1)) := monoReachOn_to_monoReach hP
    have h2 : MonoReach G c b (C.e ((ix - 1) + 1)) (C.e (ix - 1)) := by
      rw [sub_add_cancel, hx_eq]
      exact monoReach_trans (monoReach_single hxy_adj rfl) h1
    exact C.not_dom_pred (ix - 1) ⟨b, h2⟩
  have hcol_eq_g : col = g := by
    rcases hcol3 col with hc | hc | hc
    · exact absurd hc hcol_ne_r
    · exact absurd hc hcol_ne_b
    · exact hc
  rw [hcol_eq_g] at hP
  have hnot_xpred : ¬ G.Adj x (C.e (ix - 1)) := fun h1 ↦
    (h.tour.2 x (C.e (ix - 1)) hpred_ne.symm).mp h1 hpred_adj
  obtain ⟨v, w, _, ⟨hvD', hwD', hvw, hvw_g⟩, hwxpred, hxv, hnot_xw⟩ :=
    path_crossing (P := fun p ↦ G.Adj x p) hP hxy_adj hnot_xpred
  have hv_spec : v ≠ x ∧ ¬ (G.Adj x v ∧ c x v = r) := by simpa [D'] using hvD'
  have hw_spec : w ≠ x ∧ ¬ (G.Adj x w ∧ c x w = r) := by simpa [D'] using hwD'
  have hwx : G.Adj w x := (h.tour.2 w x hw_spec.1).mpr hnot_xw
  have hwx_r : c w x = r := hall_in w hwx
  have hxv_ne_g : c x v ≠ g := by
    intro hvg
    have h1 : MonoReach G c g x (C.e (ix - 1)) :=
      monoReach_trans (monoReach_single hxv hvg)
        (monoReach_trans (monoReach_single hvw hvw_g) (monoReachOn_to_monoReach hwxpred))
    have h2 : MonoReach G c g (C.e ((ix - 1) + 1)) (C.e (ix - 1)) := by
      rwa [sub_add_cancel, hx_eq]
    exact C.not_dom_pred (ix - 1) ⟨g, h2⟩
  have hxv_b : c x v = b := by
    rcases hcol3 (c x v) with h1 | h1 | h1
    · exact absurd ⟨hxv, h1⟩ hv_spec.2
    · exact h1
    · exact absurd h1 hxv_ne_g
  have hvw_ne : v ≠ w := by
    rintro rfl
    exact h.tour.1 v hvw
  exact h.no_rainbow ⟨x, v, w, hv_spec.1.symm, hvw_ne, hw_spec.1,
    hxv, hvw, hwx, by rw [hxv_b, hvw_g]; exact hgb.symm,
    by rw [hvw_g, hwx_r]; exact hgr, by rw [hwx_r, hxv_b]; exact hrb⟩

end MinCE

/-! ### Section 3: Theorem 3.1 (No vertex misses a colour) -/

section Theorem31

variable {V : Type*}

/-- Predicate that vertex `x` has no incident edges of colour `g`. -/
def MissesColour (G : Digraph V) (c : V → V → Fin 3) (x : V) (g : Fin 3) : Prop :=
  ∀ y, (G.Adj x y → c x y ≠ g) ∧ (G.Adj y x → c y x ≠ g)

lemma missesColour_rev {G : Digraph V} {c : V → V → Fin 3} {x : V} {g : Fin 3}
    (hx : MissesColour G c x g) : MissesColour (revDigraph G) (revCol c) x g :=
  fun y ↦ ⟨(hx y).2, (hx y).1⟩

lemma not_monoReach_out_of_misses {G : Digraph V} {c : V → V → Fin 3} {x v : V} {g : Fin 3}
    (hx : MissesColour G c x g) (hne : x ≠ v) : ¬ MonoReach G c g x v := by
  intro h
  obtain ⟨w, hadj, hcol, _⟩ := monoReach_first_edge h hne
  exact (hx w).1 hadj hcol

lemma not_monoReach_in_of_misses {G : Digraph V} {c : V → V → Fin 3} {x v : V} {g : Fin 3}
    (hx : MissesColour G c x g) (hne : v ≠ x) : ¬ MonoReach G c g v x := by
  intro h
  obtain ⟨w, _, hadj, hcol⟩ := monoReach_last_edge h hne
  exact (hx w).2 hadj hcol

/-- Out-neighbour of `x` in colour `col`. -/
def OutCol (G : Digraph V) (c : V → V → Fin 3) (x : V) (col : Fin 3) (v : V) : Prop :=
  G.Adj x v ∧ c x v = col

/-- In-neighbour of `x` in colour `col`. -/
def InCol (G : Digraph V) (c : V → V → Fin 3) (x : V) (col : Fin 3) (v : V) : Prop :=
  G.Adj v x ∧ c v x = col

/-- `R⁺_r` / `B⁺_b`: out-neighbour of `x` in colour `col` that also dominates `x` in `col`. -/
def OutCycle (G : Digraph V) (c : V → V → Fin 3) (x : V) (col : Fin 3) (v : V) : Prop :=
  OutCol G c x col v ∧ MonoReach G c col v x

/-- `R⁻_r` / `B⁻_b`: in-neighbour of `x` in colour `col` that is also dominated by `x` in `col`. -/
def InCycle (G : Digraph V) (c : V → V → Fin 3) (x : V) (col : Fin 3) (v : V) : Prop :=
  InCol G c x col v ∧ MonoReach G c col x v

lemma outCycle_rev_iff {G : Digraph V} {c : V → V → Fin 3} {x v : V} {col : Fin 3} :
    OutCycle (revDigraph G) (revCol c) x col v ↔ InCycle G c x col v := by
  unfold OutCycle InCycle OutCol InCol
  rw [monoReach_rev]
  rfl

lemma inCycle_rev_iff {G : Digraph V} {c : V → V → Fin 3} {x v : V} {col : Fin 3} :
    InCycle (revDigraph G) (revCol c) x col v ↔ OutCycle G c x col v := by
  unfold OutCycle InCycle OutCol InCol
  rw [monoReach_rev]
  rfl

lemma outCycle_iff_inCycle_exists {G : Digraph V} {c : V → V → Fin 3} (hG : G.IsTournament)
    {x : V} {col : Fin 3} :
    (∃ v, OutCycle G c x col v) ↔ (∃ v, InCycle G c x col v) := by
  constructor
  · rintro ⟨u, ⟨hxu, hcolu⟩, hux⟩
    have hne : u ≠ x := fun h ↦ hG.1 x (h ▸ hxu)
    obtain ⟨v, huv, hvx, hcolv⟩ := monoReach_last_edge hux hne
    exact ⟨v, ⟨hvx, hcolv⟩, monoReach_trans (monoReach_single hxu hcolu) huv⟩
  · rintro ⟨v, ⟨hvx, hcolv⟩, hxv⟩
    have hne : x ≠ v := fun h ↦ hG.1 x (h ▸ hvx)
    obtain ⟨u, hxu, hcolu, huv⟩ := monoReach_first_edge hxv hne
    exact ⟨u, ⟨hxu, hcolu⟩, monoReach_trans huv (monoReach_single hvx hcolv)⟩

/-- Lemma 3.2 (incoming): No vertex `y ≠ x, x⁺` dominates `x` in both `r` and `b`. -/
lemma not_dom_in_both {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    {x : V} {r b g : Fin 3} (hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g)
    (hx : MissesColour G c x g) {y : V} (hyx : y ≠ x) (hy_succ : y ≠ C.e (C.e.symm x + 1)) :
    ¬ (MonoReach G c r y x ∧ MonoReach G c b y x) := by
  rintro ⟨hyr, hyb⟩
  let ix := C.e.symm x
  let iy := C.e.symm y
  have hx_eq : C.e ix = x := C.e.apply_symm_apply x
  have hy_eq : C.e iy = y := C.e.apply_symm_apply y
  have hiy_ne : iy - 1 ≠ ix - 1 := by
    intro heq
    have : iy = ix := by
      have := congrArg (· + 1) heq
      simpa using this
    exact hyx (by rw [← hy_eq, ← hx_eq, this])
  have hiy_ne_ix : iy - 1 ≠ ix := by
    intro heq
    have : iy = ix + 1 := by
      have := congrArg (· + 1) heq
      simpa using this
    exact hy_succ (by rw [← hy_eq, this])
  obtain ⟨col, hdom⟩ := C.dom_of_ne_pred ix (iy - 1) hiy_ne
  rw [hx_eq] at hdom
  have hne_xy' : x ≠ C.e (iy - 1) := by
    intro heq
    exact hiy_ne_ix (C.e.injective (heq.symm.trans hx_eq.symm))
  rcases hcol3 col with hc | hc | hc
  · rw [hc] at hdom
    have h1 : MonoReach G c r (C.e ((iy - 1) + 1)) (C.e (iy - 1)) := by
      rw [sub_add_cancel, hy_eq]
      exact monoReach_trans hyr hdom
    exact C.not_dom_pred (iy - 1) ⟨r, h1⟩
  · rw [hc] at hdom
    have h1 : MonoReach G c b (C.e ((iy - 1) + 1)) (C.e (iy - 1)) := by
      rw [sub_add_cancel, hy_eq]
      exact monoReach_trans hyb hdom
    exact C.not_dom_pred (iy - 1) ⟨b, h1⟩
  · rw [hc] at hdom
    exact not_monoReach_out_of_misses hx hne_xy' hdom

/-- Lemma 3.2 (outgoing): No vertex `z ≠ x, x⁻` is dominated by `x` in both `r` and `b`. -/
lemma not_dom_out_both {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    {x : V} {r b g : Fin 3} (hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g)
    (hx : MissesColour G c x g) {z : V} (hzx : z ≠ x) (hz_pred : z ≠ C.e (C.e.symm x - 1)) :
    ¬ (MonoReach G c r x z ∧ MonoReach G c b x z) := by
  have hz_succ_rev : z ≠ C.rev.e (C.rev.e.symm x + 1) := by
    intro heq
    apply hz_pred
    rw [heq, C.rev_e, C.rev_e_symm]
    congr 1
    abel
  rintro ⟨hzr, hzb⟩
  exact not_dom_in_both C.rev hcol3 (missesColour_rev hx) hzx hz_succ_rev
    ⟨monoReach_rev.mpr hzr, monoReach_rev.mpr hzb⟩

lemma ne_succ_of_dom_x {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    {x m : V} (hdom : MonoReachable G c m x) : m ≠ C.e (C.e.symm x + 1) := by
  intro heq
  let ix := C.e.symm x
  have h1 : MonoReachable G c (C.e (ix + 1)) (C.e ix) := by
    rwa [C.e.apply_symm_apply, ← heq]
  exact C.not_dom_pred ix h1

lemma ne_pred_of_x_dom {G : Digraph V} {c : V → V → Fin 3} (C : HamCycle G c)
    {x n : V} (hdom : MonoReachable G c x n) : n ≠ C.e (C.e.symm x - 1) := by
  intro heq
  let ix := C.e.symm x
  have h1 : MonoReachable G c (C.e ((ix - 1) + 1)) (C.e (ix - 1)) := by
    rw [sub_add_cancel, C.e.apply_symm_apply]
    rwa [← heq]
  exact C.not_dom_pred (ix - 1) h1

/-- Lemma 3.3: Under `x⁻ ∈ R⁻(x)`, both `B⁺_b` and `B⁻_b` are nonempty. -/
lemma exists_blue_cycle [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (h : IsMinCE G c)
    (C : HamCycle G c) {x : V} {r b g : Fin 3}
    (hrb : r ≠ b) (hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g)
    (hx : MissesColour G c x g)
    (hxpred_r : InCol G c x r (C.e (C.e.symm x - 1))) :
    (∃ v, InCycle G c x b v) ∧ (∃ v, OutCycle G c x b v) := by
  classical
  suffices hIn : ∃ v, InCycle G c x b v from
    ⟨hIn, (outCycle_iff_inCycle_exists h.tour).mpr hIn⟩
  by_contra hnone
  push Not at hnone
  have hBminus_ne : ∃ y, InCol G c x b y := by
    by_contra hno
    push Not at hno
    apply no_monochromatic_in h C x r
    intro y hyx
    rcases hcol3 (c y x) with hc | hc | hc
    · exact hc
    · exact absurd ⟨hyx, hc⟩ (hno y)
    · exact absurd hc ((hx y).2 hyx)
  have hx_dom_Bminus : ∀ y, InCol G c x b y → MonoReach G c r x y := by
    intro y hy
    have hy_ne_x : y ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hy.1)
    have hy_ne_pred : y ≠ C.e (C.e.symm x - 1) := by
      intro heq
      rw [heq] at hy
      exact hrb (hxpred_r.2.symm.trans hy.2)
    have hdom := C.dom_of_ne_pred (C.e.symm x) (C.e.symm y) (by
      intro heq; apply hy_ne_pred; rw [← heq]; exact (C.e.apply_symm_apply y).symm)
    rw [C.e.apply_symm_apply, C.e.apply_symm_apply] at hdom
    obtain ⟨col, hcol⟩ := hdom
    rcases hcol3 col with hc | hc | hc
    · rwa [hc] at hcol
    · rw [hc] at hcol; exact absurd ⟨hy, hcol⟩ (hnone y)
    · rw [hc] at hcol; exact absurd hcol (not_monoReach_out_of_misses hx hy_ne_x.symm)
  let F : Finset V := Finset.univ.filter (fun v ↦ ¬ InCol G c x b v)
  have hx_F : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun hxx ↦ h.tour.1 x hxx.1⟩
  have hF_ne : F.Nonempty := ⟨x, hx_F⟩
  have hF_proper : F ≠ Finset.univ := by
    obtain ⟨y, hy⟩ := hBminus_ne
    intro heq
    have : y ∈ F := by rw [heq]; exact Finset.mem_univ y
    exact (Finset.mem_filter.mp this).2 hy
  obtain ⟨z, hzF, hdomz⟩ := h.min F hF_ne hF_proper
  have hxpred_F : C.e (C.e.symm x - 1) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hb ↦ hrb (hxpred_r.2.symm.trans hb.2)⟩
  have hzx : z ≠ x := by
    intro heq
    subst heq
    exact ne_pred_of_x_dom C (dominatesOn_to_monoReachable (hdomz _ hxpred_F)) rfl
  obtain ⟨col, hzx_F⟩ := hdomz x hx_F
  obtain ⟨w, hwF, _, hwx, hcol_wx⟩ := monoReachOn_last_edge hzx_F hzx
  have hcol_r : col = r := by
    rcases hcol3 col with hc | hc | hc
    · exact hc
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hwF
      exact absurd ⟨hwx, hcol_wx.trans hc⟩ hwF
    · exact absurd (hcol_wx.trans hc) ((hx w).2 hwx)
  rw [hcol_r] at hzx_F
  have hzx_r : MonoReach G c r z x := monoReachOn_to_monoReach hzx_F
  apply h.no_king
  refine ⟨z, fun w ↦ ?_⟩
  by_cases hwF : w ∈ F
  · exact dominatesOn_to_monoReachable (hdomz w hwF)
  · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hwF
    exact ⟨r, monoReach_trans hzx_r (hx_dom_Bminus w hwF)⟩

/-- Lemma 3.4: Under `x⁻ ∈ R⁻(x)`, there exists `n ∈ R⁻_r` whose successor `n⁺` is not in `B⁺(x)`. -/
lemma exists_red_inCycle_succ_not_Bplus [Fintype V] {G : Digraph V} {c : V → V → Fin 3}
    (h : IsMinCE G c) (C : HamCycle G c) {x : V} {r b g : Fin 3}
    (hrb : r ≠ b) (hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g)
    (hx : MissesColour G c x g)
    (hxpred_r : InCol G c x r (C.e (C.e.symm x - 1))) :
    ∃ n : V, InCycle G c x r n ∧ ¬ OutCol G c x b (C.e (C.e.symm n + 1)) := by
  classical
  obtain ⟨⟨y, hy_in, hxy_b⟩, _⟩ := exists_blue_cycle h C hrb hcol3 hx hxpred_r
  let S : Finset V := Finset.univ.filter (fun v ↦ ¬ InCol G c x r v ∧ ¬ OutCol G c x b v)
  have hx_S : x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun h1 ↦ h.tour.1 x h1.1, fun h1 ↦ h.tour.1 x h1.1⟩
  have hy_S : y ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun h1 ↦ hrb (h1.2.symm.trans hy_in.2), fun h1 ↦ ?_⟩
    have hyx : y ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hy_in.1)
    exact (h.tour.2 x y hyx.symm).mp h1.1 hy_in.1
  have hS_ne : S.Nonempty := ⟨x, hx_S⟩
  have hS_proper : S ≠ Finset.univ := by
    intro heq
    have : C.e (C.e.symm x - 1) ∈ S := by rw [heq]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp this).2.1 hxpred_r
  obtain ⟨z, hzS, hdomz⟩ := h.min S hS_ne hS_proper
  have hzx : z ≠ x := by
    intro heq
    subst z
    obtain ⟨col, hxy_S⟩ := hdomz y hy_S
    have hxy_ne : x ≠ y := fun h1 ↦ h.tour.1 x (h1 ▸ hy_in.1)
    cases Relation.ReflTransGen.cases_head hxy_S with
    | inl h1 => exact hxy_ne h1
    | inr hstep =>
      obtain ⟨u, ⟨_, huS, hxu, hcol_xu⟩, _⟩ := hstep
      have hcol_r : col = r := by
        rcases hcol3 col with hc | hc | hc
        · exact hc
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
          exact absurd ⟨hxu, hcol_xu.trans hc⟩ huS.2
        · exact absurd (hcol_xu.trans hc) ((hx u).1 hxu)
      rw [hcol_r] at hxy_S
      have hy_ne_pred : y ≠ C.e (C.e.symm x - 1) := ne_pred_of_x_dom C ⟨b, hxy_b⟩
      exact not_dom_out_both C hcol3 hx hxy_ne.symm hy_ne_pred
        ⟨monoReachOn_to_monoReach hxy_S, hxy_b⟩
  obtain ⟨col, hzx_S⟩ := hdomz x hx_S
  obtain ⟨w, hwS, _, hwx, hcol_wx⟩ := monoReachOn_last_edge hzx_S hzx
  have hcol_b : col = b := by
    rcases hcol3 col with hc | hc | hc
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
      exact absurd ⟨hwx, hcol_wx.trans hc⟩ hwS.1
    · exact hc
    · exact absurd (hcol_wx.trans hc) ((hx w).2 hwx)
  rw [hcol_b] at hzx_S
  have hzx_b : MonoReach G c b z x := monoReachOn_to_monoReach hzx_S
  let iz := C.e.symm z
  let n := C.e (iz - 1)
  have hz_eq : C.e iz = z := C.e.apply_symm_apply z
  have hn_ne_xpred : n ≠ C.e (C.e.symm x - 1) := by
    intro heq
    have h1 : iz - 1 = C.e.symm x - 1 := C.e.injective heq
    have h2 : iz = C.e.symm x := by
      have := congrArg (· + 1) h1
      simpa using this
    exact hzx (by rw [← hz_eq, h2, C.e.apply_symm_apply])
  have hx_dom_n : MonoReachable G c x n := by
    have h1 := C.dom_of_ne_pred (C.e.symm x) (iz - 1) (by
      intro heq; exact hn_ne_xpred (congrArg C.e heq))
    rwa [C.e.apply_symm_apply] at h1
  have hnot_xn_b : ¬ MonoReach G c b x n := by
    intro hxnb
    have h1 : MonoReach G c b (C.e ((iz - 1) + 1)) (C.e (iz - 1)) := by
      rw [sub_add_cancel, hz_eq]
      exact monoReach_trans hzx_b hxnb
    exact C.not_dom_pred (iz - 1) ⟨b, h1⟩
  have hnx : n ≠ x := by
    intro heq
    exact hnot_xn_b (heq ▸ monoReach_refl G c b x)
  have hxn_r : MonoReach G c r x n := by
    obtain ⟨c0, hc0⟩ := hx_dom_n
    rcases hcol3 c0 with hc | hc | hc
    · rwa [hc] at hc0
    · rw [hc] at hc0; exact absurd hc0 hnot_xn_b
    · rw [hc] at hc0; exact absurd hc0 (not_monoReach_out_of_misses hx hnx.symm)
  have hn_not_S : n ∉ S := by
    intro hnS
    have h1 := dominatesOn_to_monoReachable (hdomz n hnS)
    have h2 := C.not_dom_pred (iz - 1)
    rw [sub_add_cancel, hz_eq] at h2
    exact h2 h1
  have hn_not_Bplus : ¬ OutCol G c x b n := fun h1 ↦ hnot_xn_b (monoReach_single h1.1 h1.2)
  have hn_Rminus : InCol G c x r n := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hn_not_S
    rcases hn_not_S with h1 | h1
    · exact h1
    · exact absurd h1 hn_not_Bplus
  have hn_succ : C.e (C.e.symm n + 1) = z := by
    simp only [n, Equiv.symm_apply_apply, sub_add_cancel, hz_eq]
  have hz_not_Bplus : ¬ OutCol G c x b z := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
    exact hzS.2
  exact ⟨n, ⟨hn_Rminus, hxn_r⟩, by rwa [hn_succ]⟩

/-- Helper: No green edge goes from `B⁺(x)` to `R⁻(x)` (would form a rainbow triangle with `x`). -/
lemma no_green_Bplus_to_Rminus [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (h : IsMinCE G c)
    {x y z : V} {r b g : Fin 3} (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    (hy : OutCol G c x b y) (hz : InCol G c x r z) (hyz : G.Adj y z) (hcol : c y z = g) :
    False := by
  have hxy : x ≠ y := fun heq ↦ h.tour.1 x (heq ▸ hy.1)
  have hzx : z ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hz.1)
  have hyz_ne : y ≠ z := fun heq ↦ h.tour.1 y (heq ▸ hyz)
  exact h.no_rainbow ⟨x, y, z, hxy, hyz_ne, hzx, hy.1, hyz, hz.1,
    by rw [hy.2, hcol]; exact hbg,
    by rw [hcol, hz.2]; exact hrg.symm,
    by rw [hz.2, hy.2]; exact hrb⟩

/-- Proposition 3.5 (Georgakopoulos–Sprüssel 2009):
Note that this does NOT require `x⁻ ∈ R⁻(x)`, so it applies symmetrically after reversing
edges and swapping `r` and `b`. -/
lemma prop_3_5 [Fintype V] {G : Digraph V} {c : V → V → Fin 3} (h : IsMinCE G c)
    (C : HamCycle G c) {x m n : V} {r b g : Fin 3}
    (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g) (hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g)
    (hx : MissesColour G c x g)
    (hm : OutCycle G c x b m) (hn : InCycle G c x r n)
    (hmn_succ : m ≠ C.e (C.e.symm n + 1)) :
    ∃ p : V, OutCycle G c x r p ∧
      inArc (C.e.symm m) (C.e.symm n) (C.e.symm p) ∧
      ∀ w : V, inArc (C.e.symm m) (C.e.symm p) (C.e.symm w) → ¬ InCol G c x b w := by
  classical
  let im := C.e.symm m
  let in_ := C.e.symm n
  have hm_eq : C.e im = m := C.e.apply_symm_apply m
  have hn_eq : C.e in_ = n := C.e.apply_symm_apply n
  have hm_ne_x : m ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hm.1.1)
  have hm_ne_xsucc : m ≠ C.e (C.e.symm x + 1) := ne_succ_of_dom_x C ⟨b, hm.2⟩
  have hin_ne_pred : in_ ≠ im - 1 := by
    intro heq
    apply hmn_succ
    have h1 : im = in_ + 1 := by
      have := congrArg (· + 1) heq
      simpa using this.symm
    rw [← hm_eq, h1]
  have no_green_path_in_Bplus_Rminus : ∀ {v : V} {U : Finset V},
      InCol G c x r v →
      (∀ w ∈ U, OutCol G c x b w ∨ InCol G c x r w ∨ w = x) →
      ¬ MonoReachOn G c U g m v := by
    intro v U hv hU hP
    have hm_Bplus : OutCol G c x b m := hm.1
    have hv_not_Bplus : ¬ OutCol G c x b v := fun h1 ↦
      (h.tour.2 x v (fun heq ↦ h.tour.1 x (heq ▸ hv.1))).mp h1.1 hv.1
    obtain ⟨a, d, _, ⟨_, hdU, had, hcol_ad⟩, _, ha_Bplus, hd_not_Bplus⟩ :=
      path_crossing (P := fun w ↦ OutCol G c x b w) hP hm_Bplus hv_not_Bplus
    rcases hU d hdU with hd_B | hd_R | rfl
    · exact hd_not_Bplus hd_B
    · exact no_green_Bplus_to_Rminus h hrb hrg hbg ha_Bplus hd_R had hcol_ad
    · exact (hx a).2 had hcol_ad
  have m_only_green_to_Rminus_r : ∀ {v : V}, InCycle G c x r v →
      ¬ MonoReach G c r m v ∧ ¬ MonoReach G c b m v := by
    intro v hv
    have hv_ne_x : v ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hv.1.1)
    have hv_ne_xpred : v ≠ C.e (C.e.symm x - 1) := ne_pred_of_x_dom C ⟨r, hv.2⟩
    refine ⟨fun hmr ↦ ?_, fun hmb ↦ ?_⟩
    · exact not_dom_in_both C hcol3 hx hm_ne_x hm_ne_xsucc
        ⟨monoReach_trans hmr (monoReach_single hv.1.1 hv.1.2), hm.2⟩
    · exact not_dom_out_both C hcol3 hx hv_ne_x hv_ne_xpred
        ⟨hv.2, monoReach_trans (monoReach_single hm.1.1 hm.1.2) hmb⟩
  -- Step 1: `mCn` must meet `R⁺(x) ∪ B⁻(x)`.
  have hmeet_RB : ∃ v, inArc im in_ (C.e.symm v) ∧ (OutCol G c x r v ∨ InCol G c x b v) := by
    by_contra hno
    push Not at hno
    obtain ⟨col, hP⟩ := C.dom_in_arc h hin_ne_pred
    rw [hm_eq, hn_eq] at hP
    have hnot_rb := m_only_green_to_Rminus_r hn
    rcases hcol3 col with hc | hc | hc
    · rw [hc] at hP; exact hnot_rb.1 (monoReachOn_to_monoReach hP)
    · rw [hc] at hP; exact hnot_rb.2 (monoReachOn_to_monoReach hP)
    · rw [hc] at hP
      apply no_green_path_in_Bplus_Rminus hn.1 (U := C.arc im in_) _ hP
      intro w hw
      have hw_in : inArc im in_ (C.e.symm w) := C.mem_arc_iff.mp hw
      have ⟨hnot_Rr, hnot_Bb⟩ := hno w hw_in
      by_cases hwx : w = x
      · exact Or.inr (Or.inr hwx)
      · by_cases hxw : G.Adj x w
        · rcases hcol3 (c x w) with hc' | hc' | hc'
          · exact absurd ⟨hxw, hc'⟩ hnot_Rr
          · exact Or.inl ⟨hxw, hc'⟩
          · exact absurd hc' ((hx w).1 hxw)
        · have hwx_adj : G.Adj w x := (h.tour.2 w x hwx).mpr hxw
          rcases hcol3 (c w x) with hc' | hc' | hc'
          · exact Or.inr (Or.inl ⟨hwx_adj, hc'⟩)
          · exact absurd ⟨hwx_adj, hc'⟩ hnot_Bb
          · exact absurd hc' ((hx w).2 hwx_adj)
  -- Pick the FIRST vertex `r0` on `mCn` in `R⁺(x) ∪ B⁻(x)`.
  let hit : Finset V := (C.arc im in_).filter (fun v ↦ OutCol G c x r v ∨ InCol G c x b v)
  have hhit_ne : hit.Nonempty := by
    obtain ⟨v, hv1, hv2⟩ := hmeet_RB
    exact ⟨v, Finset.mem_filter.mpr ⟨C.mem_arc_iff.mpr hv1, hv2⟩⟩
  obtain ⟨r0, hr0_mem, hr0_min⟩ :=
    Finset.exists_min_image hit (fun v ↦ cdist im (C.e.symm v)) hhit_ne
  have hr0_arc : inArc im in_ (C.e.symm r0) := C.mem_arc_iff.mp (Finset.mem_filter.mp hr0_mem).1
  have hr0_RB : OutCol G c x r r0 ∨ InCol G c x b r0 := (Finset.mem_filter.mp hr0_mem).2
  let ir0 := C.e.symm r0
  have hr0_eq : C.e ir0 = r0 := C.e.apply_symm_apply r0
  have hr0_ne_m : r0 ≠ m := by
    intro heq
    rw [heq] at hr0_RB
    rcases hr0_RB with hRr | hBb
    · exact hrb (hRr.2.symm.trans hm.1.2)
    · exact (h.tour.2 x m hm_ne_x.symm).mp hm.1.1 hBb.1
  have hir0_ne_im : ir0 ≠ im := fun heq ↦ hr0_ne_m (by rw [← hr0_eq, heq, hm_eq])
  have hbefore_r0 : ∀ w ∈ C.arc im (ir0 - 1),
      OutCol G c x b w ∨ InCol G c x r w ∨ w = x := by
    intro w hw
    have hw_arc_pred : inArc im (ir0 - 1) (C.e.symm w) := C.mem_arc_iff.mp hw
    have hw_lt : cdist im (C.e.symm w) < cdist im ir0 :=
      lt_of_le_of_lt hw_arc_pred (cdist_pred_lt C.hN hir0_ne_im)
    have hw_in_mn : inArc im in_ (C.e.symm w) := le_trans (le_of_lt hw_lt) hr0_arc
    have hw_not_hit : w ∉ hit := fun hmem ↦ not_le.mpr hw_lt (hr0_min w hmem)
    have ⟨hnot_Rr, hnot_Bb⟩ : ¬ OutCol G c x r w ∧ ¬ InCol G c x b w := by
      have h1 : ¬ (OutCol G c x r w ∨ InCol G c x b w) := fun hor ↦
        hw_not_hit (Finset.mem_filter.mpr ⟨C.mem_arc_iff.mpr hw_in_mn, hor⟩)
      exact not_or.mp h1
    by_cases hwx : w = x
    · exact Or.inr (Or.inr hwx)
    · by_cases hxw : G.Adj x w
      · rcases hcol3 (c x w) with hc | hc | hc
        · exact absurd ⟨hxw, hc⟩ hnot_Rr
        · exact Or.inl ⟨hxw, hc⟩
        · exact absurd hc ((hx w).1 hxw)
      · have hwx_adj : G.Adj w x := (h.tour.2 w x hwx).mpr hxw
        rcases hcol3 (c w x) with hc | hc | hc
        · exact Or.inr (Or.inl ⟨hwx_adj, hc⟩)
        · exact absurd ⟨hwx_adj, hc⟩ hnot_Bb
        · exact absurd hc ((hx w).2 hwx_adj)
  have hir0_pred_ne : ir0 - 1 ≠ im - 1 := by
    intro heq
    have : ir0 = im := by
      have := congrArg (· + 1) heq
      simpa using this
    exact hir0_ne_im this
  have hpred_not_Rminus_r : ¬ InCycle G c x r (C.e (ir0 - 1)) := by
    intro hpred_Rr
    obtain ⟨col, hP⟩ := C.dom_in_arc h hir0_pred_ne
    rw [hm_eq] at hP
    have hnot_rb := m_only_green_to_Rminus_r hpred_Rr
    rcases hcol3 col with hc | hc | hc
    · rw [hc] at hP; exact hnot_rb.1 (monoReachOn_to_monoReach hP)
    · rw [hc] at hP; exact hnot_rb.2 (monoReachOn_to_monoReach hP)
    · rw [hc] at hP; exact no_green_path_in_Bplus_Rminus hpred_Rr.1 hbefore_r0 hP
  -- Step 2: Rule out `r0 ∈ B⁻(x)`.
  have hr0_not_Bminus : ¬ InCol G c x b r0 := by
    intro hr0_Bb
    have hnot_x_pred_b : ¬ MonoReach G c b x (C.e (ir0 - 1)) := by
      intro hxb
      have h1 : MonoReach G c b (C.e ((ir0 - 1) + 1)) (C.e (ir0 - 1)) := by
        rw [sub_add_cancel, hr0_eq]
        exact monoReach_trans (monoReach_single hr0_Bb.1 hr0_Bb.2) hxb
      exact C.not_dom_pred (ir0 - 1) ⟨b, h1⟩
    have hpred_ne_x : C.e (ir0 - 1) ≠ x := by
      intro heq
      exact hnot_x_pred_b (heq ▸ monoReach_refl G c b x)
    have hpred_not_Bplus : ¬ OutCol G c x b (C.e (ir0 - 1)) := fun h1 ↦
      hnot_x_pred_b (monoReach_single h1.1 h1.2)
    have hpred_mem : C.e (ir0 - 1) ∈ C.arc im (ir0 - 1) :=
      C.mem_arc_e_iff.mpr (inArc_self_right im (ir0 - 1))
    have hpred_Rminus : InCol G c x r (C.e (ir0 - 1)) := by
      rcases hbefore_r0 _ hpred_mem with hB | hR | hx'
      · exact absurd hB hpred_not_Bplus
      · exact hR
      · exact absurd hx' hpred_ne_x
    have hr0_ne_x : r0 ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hr0_Bb.1)
    have hpred_ne_xpred : ir0 - 1 ≠ C.e.symm x - 1 := by
      intro heq
      have h1 : ir0 = C.e.symm x := by
        have := congrArg (· + 1) heq
        simpa using this
      exact hr0_ne_x (by rw [← hr0_eq, h1, C.e.apply_symm_apply])
    obtain ⟨col, hdom⟩ := C.dom_of_ne_pred (C.e.symm x) (ir0 - 1) hpred_ne_xpred
    rw [C.e.apply_symm_apply] at hdom
    have hxr : MonoReach G c r x (C.e (ir0 - 1)) := by
      rcases hcol3 col with hc | hc | hc
      · rwa [hc] at hdom
      · rw [hc] at hdom; exact absurd hdom hnot_x_pred_b
      · rw [hc] at hdom; exact absurd hdom (not_monoReach_out_of_misses hx hpred_ne_x.symm)
    exact hpred_not_Rminus_r ⟨hpred_Rminus, hxr⟩
  have hr0_Rplus : OutCol G c x r r0 := hr0_RB.resolve_right hr0_not_Bminus
  have hno_Bminus_mCr0 : ∀ w : V, inArc im ir0 (C.e.symm w) → ¬ InCol G c x b w := by
    intro w hw hw_Bb
    by_cases hwr : w = r0
    · exact hr0_not_Bminus (hwr ▸ hw_Bb)
    · have hw_in_mn : inArc im in_ (C.e.symm w) := inArc_trans hr0_arc hw
      have hw_hit : w ∈ hit := Finset.mem_filter.mpr ⟨C.mem_arc_iff.mpr hw_in_mn, Or.inr hw_Bb⟩
      have hle : cdist im ir0 ≤ cdist im (C.e.symm w) := hr0_min w hw_hit
      have heq : cdist im (C.e.symm w) = cdist im ir0 := le_antisymm hw hle
      have hsub : C.e.symm w = ir0 := by
        have h1 : cdist im (C.e.symm w) + cdist (C.e.symm w) ir0 = cdist im ir0 :=
          cdist_add_of_inArc hw
        have h2 : cdist (C.e.symm w) ir0 = 0 := by omega
        exact cdist_eq_zero.mp h2
      exact hwr (by rw [← hr0_eq, ← hsub, C.e.apply_symm_apply])
  -- Step 3: Show `r0 ∈ R⁺_r`.
  have hx_not_in_mCr0 : ¬ inArc im ir0 (C.e.symm x) := by
    intro hx_in
    have hix_ne_pred : C.e.symm x ≠ im - 1 := by
      intro heq
      apply hm_ne_xsucc
      have h1 : im = C.e.symm x + 1 := by
        have := congrArg (· + 1) heq
        simpa using this.symm
      rw [← hm_eq, h1]
    obtain ⟨col, hmx_arc⟩ := C.dom_in_arc h hix_ne_pred
    rw [hm_eq, C.e.apply_symm_apply] at hmx_arc
    have hcol_b : col = b := by
      rcases hcol3 col with hc | hc | hc
      · rw [hc] at hmx_arc
        exact absurd ⟨monoReachOn_to_monoReach hmx_arc, hm.2⟩
          (not_dom_in_both C hcol3 hx hm_ne_x hm_ne_xsucc)
      · exact hc
      · rw [hc] at hmx_arc
        exact absurd (monoReachOn_to_monoReach hmx_arc) (not_monoReach_in_of_misses hx hm_ne_x)
    rw [hcol_b] at hmx_arc
    obtain ⟨v, hv_arc, _, hvx, hvx_b⟩ := monoReachOn_last_edge hmx_arc hm_ne_x
    have hv_in_mCr0 : inArc im ir0 (C.e.symm v) :=
      inArc_trans hx_in (C.mem_arc_iff.mp hv_arc)
    exact hno_Bminus_mCr0 v hv_in_mCr0 ⟨hvx, hvx_b⟩
  have hpred_ne_x : C.e (ir0 - 1) ≠ x := by
    intro heq
    apply hx_not_in_mCr0
    have : C.e.symm x = ir0 - 1 := by rw [← heq, Equiv.symm_apply_apply]
    rw [this]
    exact inArc_pred C.hN (inArc_self_right im ir0) hir0_ne_im
  have hx_dom_pred_b : MonoReach G c b x (C.e (ir0 - 1)) := by
    have hpred_mem : C.e (ir0 - 1) ∈ C.arc im (ir0 - 1) :=
      C.mem_arc_e_iff.mpr (inArc_self_right im (ir0 - 1))
    rcases hbefore_r0 _ hpred_mem with hB | hR | hx'
    · exact monoReach_single hB.1 hB.2
    · have hr0_ne_x : r0 ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hr0_Rplus.1)
      have hpred_ne_xpred : ir0 - 1 ≠ C.e.symm x - 1 := by
        intro heq
        have h1 : ir0 = C.e.symm x := by
          have := congrArg (· + 1) heq
          simpa using this
        exact hr0_ne_x (by rw [← hr0_eq, h1, C.e.apply_symm_apply])
      obtain ⟨col, hdom⟩ := C.dom_of_ne_pred (C.e.symm x) (ir0 - 1) hpred_ne_xpred
      rw [C.e.apply_symm_apply] at hdom
      rcases hcol3 col with hc | hc | hc
      · rw [hc] at hdom; exact absurd ⟨hR, hdom⟩ hpred_not_Rminus_r
      · rwa [hc] at hdom
      · rw [hc] at hdom; exact absurd hdom (not_monoReach_out_of_misses hx hpred_ne_x.symm)
    · exact absurd hx' hpred_ne_x
  have hir0_ne_xsucc : C.e.symm x ≠ ir0 - 1 := fun heq ↦
    hpred_ne_x (by rw [← heq, C.e.apply_symm_apply])
  obtain ⟨col, hr0_dom_x⟩ := C.dom_of_ne_pred ir0 (C.e.symm x) hir0_ne_xsucc
  rw [hr0_eq, C.e.apply_symm_apply] at hr0_dom_x
  have hr0_ne_x : r0 ≠ x := fun heq ↦ h.tour.1 x (heq ▸ hr0_Rplus.1)
  have hr0_dom_r : MonoReach G c r r0 x := by
    rcases hcol3 col with hc | hc | hc
    · rwa [hc] at hr0_dom_x
    · exfalso
      rw [hc] at hr0_dom_x
      have h1 : MonoReach G c b (C.e ((ir0 - 1) + 1)) (C.e (ir0 - 1)) := by
        rw [sub_add_cancel, hr0_eq]
        exact monoReach_trans hr0_dom_x hx_dom_pred_b
      exact C.not_dom_pred (ir0 - 1) ⟨b, h1⟩
    · rw [hc] at hr0_dom_x; exact absurd hr0_dom_x (not_monoReach_in_of_misses hx hr0_ne_x)
  exact ⟨r0, ⟨hr0_Rplus, hr0_dom_r⟩, hr0_arc, hno_Bminus_mCr0⟩

/-- Corollary 3.6 (Georgakopoulos–Sprüssel 2009):
For every `m ∈ B⁺_b` and `n ∈ R⁻_r` with `m ≠ n⁺`, `mCn` contains a strictly shorter
subpath `pCt` with `p ∈ R⁺_r`, `t ∈ B⁻_b`, `p ≠ t⁺`, and `cdist p t < cdist m n`. -/
lemma cor_3_6 [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → Fin 3} (h : IsMinCE G c)
    (C : HamCycle G c) {x m n : V} {r b g : Fin 3}
    (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g) (hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g)
    (hx : MissesColour G c x g)
    (hm : OutCycle G c x b m) (hn : InCycle G c x r n)
    (hmn_succ : m ≠ C.e (C.e.symm n + 1)) :
    ∃ p t : V, OutCycle G c x r p ∧ InCycle G c x b t ∧
      p ≠ C.e (C.e.symm t + 1) ∧
      cdist (C.e.symm p) (C.e.symm t) < cdist (C.e.symm m) (C.e.symm n) := by
  obtain ⟨p, hp, hp_arc, hp_noB⟩ := prop_3_5 h C hrb hrg hbg hcol3 hx hm hn hmn_succ
  have hnm_succ_rev : n ≠ C.rev.e (C.rev.e.symm m + 1) := by
    intro heq
    apply hmn_succ
    have heq' : n = C.e (-(-C.e.symm m + 1)) := heq
    have h1 : C.e.symm n = -(-C.e.symm m + 1) := by rw [heq', Equiv.symm_apply_apply]
    have h2 : C.e.symm m = C.e.symm n + 1 := by rw [h1]; abel
    rw [← h2, C.e.apply_symm_apply]
  have hcol3_swap : ∀ col : Fin 3, col = b ∨ col = r ∨ col = g := fun col ↦ by
    rcases hcol3 col with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  obtain ⟨t, ht_rev, ht_arc_rev, _⟩ :=
    prop_3_5 h.rev C.rev hrb.symm hbg hrg hcol3_swap (missesColour_rev hx)
      (outCycle_rev_iff.mpr hn) (inCycle_rev_iff.mpr hm) hnm_succ_rev
  have ht : InCycle G c x b t := outCycle_rev_iff.mp ht_rev
  have ht_arc : inArc (C.e.symm m) (C.e.symm n) (C.e.symm t) := by
    rw [C.rev_e_symm, C.rev_e_symm, C.rev_e_symm] at ht_arc_rev
    exact (inArc_neg_iff (C.e.symm m) (C.e.symm n) (C.e.symm t)).mp ht_arc_rev
  have hlt_pt : cdist (C.e.symm m) (C.e.symm p) < cdist (C.e.symm m) (C.e.symm t) := by
    by_contra hle
    exact hp_noB t (not_lt.mp hle) ht.1
  have hp_ne_m : C.e.symm p ≠ C.e.symm m := by
    intro heq
    have hpm : p = m := C.e.symm.injective heq
    exact hrb ((hpm ▸ hp.1.2).symm.trans hm.1.2)
  have hpos_mp : 0 < cdist (C.e.symm m) (C.e.symm p) :=
    Nat.pos_of_ne_zero (mt cdist_eq_zero.mp hp_ne_m.symm)
  have hadd_mpt : cdist (C.e.symm m) (C.e.symm p) + cdist (C.e.symm p) (C.e.symm t) =
      cdist (C.e.symm m) (C.e.symm t) :=
    cdist_add_of_inArc (le_of_lt hlt_pt)
  have hdist_lt : cdist (C.e.symm p) (C.e.symm t) < cdist (C.e.symm m) (C.e.symm n) := by
    have hmt_le : cdist (C.e.symm m) (C.e.symm t) ≤ cdist (C.e.symm m) (C.e.symm n) := ht_arc
    omega
  have hpt_ne_succ : p ≠ C.e (C.e.symm t + 1) := by
    intro heq
    have h1 : C.e.symm t = C.e.symm p - 1 := by
      have : C.e.symm p = C.e.symm t + 1 := by rw [heq, Equiv.symm_apply_apply]
      rw [this]; abel
    have h2 : cdist (C.e.symm p) (C.e.symm t) = C.N - 1 :=
      (cdist_eq_sub_one C.hN _ _).mpr h1
    have h3 : cdist (C.e.symm m) (C.e.symm n) < C.N := cdist_lt (by omega) _ _
    omega
  exact ⟨p, t, hp, ht, hpt_ne_succ, hdist_lt⟩

/-- Theorem 3.1 (Georgakopoulos–Sprüssel 2009):
In a minimal counterexample to the 3-colour Sands–Sauer–Woodrow conjecture,
no vertex can miss a colour. -/
theorem theorem_3_1 [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → Fin 3}
    (h : IsMinCE G c) (x : V) (g : Fin 3) (hx : MissesColour G c x g) : False := by
  obtain ⟨C⟩ := exists_hamCycle h
  have hno_pair : ∀ (d : ℕ) (r b : Fin 3),
      r ≠ b → r ≠ g → b ≠ g → (∀ col : Fin 3, col = r ∨ col = b ∨ col = g) →
      ∀ m n : V, OutCycle G c x b m → InCycle G c x r n →
        m ≠ C.e (C.e.symm n + 1) → cdist (C.e.symm m) (C.e.symm n) = d → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro r b hrb hrg hbg hcol3 m n hm hn hmn hd
      obtain ⟨p, t, hp, ht, hpt, hlt⟩ := cor_3_6 h C hrb hrg hbg hcol3 hx hm hn hmn
      have hcol3_swap : ∀ col : Fin 3, col = b ∨ col = r ∨ col = g := fun col ↦ by
        rcases hcol3 col with h1 | h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      exact ih (cdist (C.e.symm p) (C.e.symm t)) (hd ▸ hlt) b r hrb.symm hbg hrg hcol3_swap
        p t hp ht hpt rfl
  let xpred := C.e (C.e.symm x - 1)
  have hxpred_adj : G.Adj xpred x := by
    have := C.adj_succ (C.e.symm x - 1)
    rwa [sub_add_cancel, C.e.apply_symm_apply] at this
  let r := c xpred x
  have hrg : r ≠ g := (hx xpred).2 hxpred_adj
  obtain ⟨b, hbg, hbr, hcol3'⟩ := third_colour hrg.symm
  have hcol3 : ∀ col : Fin 3, col = r ∨ col = b ∨ col = g := fun col ↦ by
    rcases hcol3' col with h1 | h1 | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  have hxpred_r : InCol G c x r xpred := ⟨hxpred_adj, rfl⟩
  obtain ⟨_, ⟨m, hm⟩⟩ := exists_blue_cycle h C hbr.symm hcol3 hx hxpred_r
  obtain ⟨n, hn, hn_succ_not_B⟩ :=
    exists_red_inCycle_succ_not_Bplus h C hbr.symm hcol3 hx hxpred_r
  have hmn : m ≠ C.e (C.e.symm n + 1) := fun heq ↦ hn_succ_not_B (heq ▸ hm.1)
  exact hno_pair (cdist (C.e.symm m) (C.e.symm n)) r b hbr.symm hrg hbg hcol3 m n hm hn hmn rfl

end Theorem31

end SandsSauerWoodrow.TwoColoursAtEachVertexProof

/-! ### Main theorem -/

namespace SandsSauerWoodrow

open TwoColoursAtEachVertexProof

/-- The answer is yes when every vertex meets arcs of at most two of the three colours [GR05],
[GS09]. -/
theorem sands_sauer_woodrow.variants.two_colours_at_each_vertex {V : Type} [Fintype V]
    [Nonempty V] (G : Digraph V) (c : V → V → Fin 3) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (hv : ∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  classical
  by_contra hno
  let Bad (n : ℕ) : Prop :=
    ∃ S : Finset V, S.card = n ∧ S.Nonempty ∧ ¬ ∃ v ∈ S, ∀ w ∈ S, DominatesOn G c S v w
  have hBad_univ : Bad (Fintype.card V) := by
    refine ⟨Finset.univ, Finset.card_univ, Finset.univ_nonempty, ?_⟩
    rintro ⟨v, -, hdom⟩
    exact hno ⟨v, fun w ↦ monoReachable_iff_dominatesOn_univ.mpr (hdom w (Finset.mem_univ w))⟩
  have hExBad : ∃ n, Bad n := ⟨Fintype.card V, hBad_univ⟩
  let n0 := Nat.find hExBad
  obtain ⟨S, hScard, hSne, hSno⟩ := Nat.find_spec hExBad
  let W := {x : V // x ∈ S}
  let G' : Digraph W := ⟨fun u v ↦ G.Adj u.1 v.1⟩
  let c' : W → W → Fin 3 := fun u v ↦ c u.1 v.1
  have hreach_sub : ∀ (T : Finset W) (i : Fin 3) (u v : W),
      MonoReachOn G c (T.image Subtype.val) i u.1 v.1 → MonoReachOn G' c' T i u v := by
    intro T i u v hreach
    have hgen : ∀ a b : V, MonoReachOn G c (T.image Subtype.val) i a b →
        ∀ (ha : a ∈ S) (hb : b ∈ S), MonoReachOn G' c' T i ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hr
      induction hr with
      | refl => intro ha hb; exact Relation.ReflTransGen.refl
      | @tail b d _ hbd ih =>
        intro ha hd
        obtain ⟨⟨b', hb'⟩, hb'T, rfl⟩ := Finset.mem_image.mp hbd.1
        obtain ⟨⟨d', hd'⟩, hd'T, hd_eq⟩ := Finset.mem_image.mp hbd.2.1
        have hstep : MonoReachOn G' c' T i ⟨b', hb'⟩ ⟨d, hd⟩ := by
          apply Relation.ReflTransGen.single
          refine ⟨hb'T, ?_, hbd.2.2⟩
          have : (⟨d, hd⟩ : W) = ⟨d', hd'⟩ := Subtype.ext hd_eq.symm
          rwa [this]
        exact Relation.ReflTransGen.trans (ih ha hb') hstep
    exact hgen u.1 v.1 hreach u.2 v.2
  have hreach_up : ∀ (i : Fin 3) (u v : W),
      MonoReach G' c' i u v → MonoReachOn G c S i u.1 v.1 := by
    intro i u v hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b d _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨b.2, d.2, hbc⟩
  have hMinCE : IsMinCE G' c' := {
    nonempty := let ⟨x, hx⟩ := hSne; ⟨⟨x, hx⟩⟩
    tour := ⟨fun v ↦ hG.1 v.1, fun u v hne ↦ hG.2 u.1 v.1 (Subtype.coe_ne_coe.mpr hne)⟩
    no_rainbow := by
      rintro ⟨x, y, z, hxy, hyz, hzx, h1, h2, h3, hc1, hc2, hc3⟩
      exact hcyc ⟨x.1, y.1, z.1, Subtype.coe_ne_coe.mpr hxy, Subtype.coe_ne_coe.mpr hyz,
        Subtype.coe_ne_coe.mpr hzx, h1, h2, h3, hc1, hc2, hc3⟩
    no_king := by
      rintro ⟨v, hv⟩
      apply hSno
      refine ⟨v.1, v.2, fun w hw ↦ ?_⟩
      obtain ⟨i, hi⟩ := hv ⟨w, hw⟩
      exact ⟨i, hreach_up i v ⟨w, hw⟩ hi⟩
    min := by
      intro T hTne hTproper
      let T' : Finset V := T.image Subtype.val
      have hT'sub : T' ⊆ S := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.2
      have hT'card : T'.card < n0 := by
        dsimp only [n0]
        rw [← hScard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hT'sub, fun heq ↦ hTproper ?_⟩
        ext w
        simp only [Finset.mem_univ, iff_true]
        have : w.1 ∈ T' := heq.symm ▸ w.2
        obtain ⟨u, huT, huw⟩ := Finset.mem_image.mp this
        have : u = w := Subtype.ext huw
        rwa [← this]
      have hT'ne : T'.Nonempty := hTne.image Subtype.val
      have hnotBad : ¬ Bad T'.card := Nat.find_min hExBad hT'card
      have hdom' : ∃ v ∈ T', ∀ w ∈ T', DominatesOn G c T' v w := by
        by_contra hno'
        exact hnotBad ⟨T', rfl, hT'ne, hno'⟩
      obtain ⟨v, hvT', hdomv⟩ := hdom'
      obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp hvT'
      refine ⟨u, huT, fun w hwT ↦ ?_⟩
      obtain ⟨i, hi⟩ := hdomv w.1 (Finset.mem_image_of_mem Subtype.val hwT)
      exact ⟨i, hreach_sub T i u w hi⟩
  }
  obtain ⟨x0, hx0⟩ := hSne
  let x : W := ⟨x0, hx0⟩
  obtain ⟨g, hg⟩ := hv x0
  have hx_miss : MissesColour G' c' x g := fun y ↦ hg y.1
  exact theorem_3_1 hMinCE x g hx_miss

end SandsSauerWoodrow
