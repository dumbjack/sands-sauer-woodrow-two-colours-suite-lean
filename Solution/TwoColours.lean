module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Solution.Defs

@[expose] public section

namespace SandsSauerWoodrow
private lemma exists_monoReachable_finset {V : Type} [DecidableEq V]
    (G : Digraph V) (c : V → V → Fin 2) (hG : G.IsTournament) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → S.Nonempty →
      ∃ v ∈ S, ∀ w ∈ S, MonoReachable G c v w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hne
    obtain ⟨x, hxS⟩ := hne
    let S' : Finset V := S.erase x
    by_cases hS' : S'.Nonempty
    · have hS'_card : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hxS
      obtain ⟨y, hyS', hyReach⟩ := ih S'.card hS'_card S' rfl hS'
      have hyx : y ≠ x := (Finset.mem_erase.mp hyS').1
      have hyS : y ∈ S := (Finset.mem_erase.mp hyS').2
      by_cases hyAdjx : G.Adj y x
      · refine ⟨y, hyS, fun w hwS => ?_⟩
        by_cases hwx : w = x
        · subst hwx
          exact ⟨c y w, Relation.ReflTransGen.single ⟨hyAdjx, rfl⟩⟩
        · exact hyReach w (Finset.mem_erase.mpr ⟨hwx, hwS⟩)
      · have hxAdjy : G.Adj x y := (hG.2 x y hyx.symm).mpr hyAdjx
        let c₀ : Fin 2 := c x y
        let c₁ : Fin 2 := if c₀ = 0 then 1 else 0
        have hc_cases : ∀ i : Fin 2, i = c₀ ∨ i = c₁ := by
          intro i
          by_cases h0 : c₀ = 0
          · rcases i with ⟨ival, hival⟩
            have : ival = 0 ∨ ival = 1 := by omega
            rcases this with rfl | rfl
            · left; ext; simp [h0]
            · right; ext; simp [c₁, h0]
          · have h1 : c₀ = 1 := by
              rcases c₀ with ⟨cval, hcval⟩
              have : cval = 1 := by
                by_contra hne
                apply h0; ext; simp; omega
              ext; exact this
            rcases i with ⟨ival, hival⟩
            have : ival = 0 ∨ ival = 1 := by omega
            rcases this with rfl | rfl
            · right; ext; simp [c₁, h0]
            · left; ext; simp [h1]
        classical
        let B : Finset V :=
          S'.filter (fun w => ¬ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = c₀) y w)
        let T : Finset V := insert x B
        have hT_sub : T ⊆ S := by
          intro w hwT
          rcases Finset.mem_insert.mp hwT with rfl | hwB
          · exact hxS
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hwB).1).2
        have hy_not_T : y ∉ T := by
          intro hyT
          rcases Finset.mem_insert.mp hyT with h | hyB
          · exact hyx h
          · exact (Finset.mem_filter.mp hyB).2 Relation.ReflTransGen.refl
        have hT_ssub : T ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun hEq => hy_not_T (hEq ▸ hyS)⟩
        have hT_card : T.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hT_ssub
        obtain ⟨z, hzT, hzReach⟩ := ih T.card hT_card T rfl ⟨x, Finset.mem_insert_self x B⟩
        obtain ⟨i, hzx⟩ := hzReach x (Finset.mem_insert_self x B)
        rcases hc_cases i with rfl | rfl
        · refine ⟨z, hT_sub hzT, fun w hwS => ?_⟩
          by_cases hwT : w ∈ T
          · exact hzReach w hwT
          · have hwx : w ≠ x := fun h => hwT (h ▸ Finset.mem_insert_self x B)
            have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwx, hwS⟩
            have hyw : Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = c₀) y w := by
              by_contra hnot
              exact hwT (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwS', hnot⟩))
            exact ⟨c₀, hzx.trans (Relation.ReflTransGen.head ⟨hxAdjy, rfl⟩ hyw)⟩
        · by_cases hzx_eq : z = x
          · subst hzx_eq
            refine ⟨z, hxS, fun w hwS => ?_⟩
            by_cases hwT : w ∈ T
            · exact hzReach w hwT
            · have hwx : w ≠ z := fun h => hwT (h ▸ Finset.mem_insert_self z B)
              have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwx, hwS⟩
              have hyw : Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = c₀) y w := by
                by_contra hnot
                exact hwT (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwS', hnot⟩))
              exact ⟨c₀, Relation.ReflTransGen.head ⟨hxAdjy, rfl⟩ hyw⟩
          · have hzB : z ∈ B := (Finset.mem_insert.mp hzT).resolve_left hzx_eq
            have hzS' : z ∈ S' := (Finset.mem_filter.mp hzB).1
            have hnot_c0 : ¬ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = c₀) y z :=
              (Finset.mem_filter.mp hzB).2
            obtain ⟨j, hyz⟩ := hyReach z hzS'
            have hj : j = c₁ := (hc_cases j).resolve_left (fun h => hnot_c0 (h ▸ hyz))
            have hyx_c1 : Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = c₁) y x :=
              (hj ▸ hyz).trans hzx
            refine ⟨y, hyS, fun w hwS => ?_⟩
            by_cases hwx : w = x
            · subst hwx
              exact ⟨c₁, hyx_c1⟩
            · exact hyReach w (Finset.mem_erase.mpr ⟨hwx, hwS⟩)
    · refine ⟨x, hxS, fun w hwS => ?_⟩
      have hwx : w = x := by
        by_contra hne_wx
        exact hS' ⟨w, Finset.mem_erase.mpr ⟨hne_wx, hwS⟩⟩
      subst hwx
      exact ⟨0, Relation.ReflTransGen.refl⟩

/-- In a finite tournament whose arcs are coloured with two colours, some vertex reaches every
other vertex by a monochromatic directed path [SSW82]. -/
theorem sands_sauer_woodrow.variants.two_colours {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (c : V → V → Fin 2) (hG : G.IsTournament) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  classical
  obtain ⟨v, -, hv⟩ :=
    exists_monoReachable_finset G c hG (Finset.univ : Finset V).card Finset.univ rfl
      Finset.univ_nonempty
  exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩

end SandsSauerWoodrow
