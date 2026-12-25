module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The vertices with exactly three partner groups, positive/rankgraph.md (1).
A function which is constant along the two edges of different types at every
vertex takes each nonzero value at four vertices at least. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type} [DecidableEq V]

/-- A closed set of vertices has at least four elements, since a triangle has no
alternating pair of edge types. -/
theorem four_le (T : Finset V) (q : V → Fin 2 → V) (v : V) (hv : v ∈ T)
    (closed : ∀ i ∈ T, ∀ n, q i n ∈ T) (ne : ∀ i ∈ T, ∀ n, q i n ≠ i)
    (two : ∀ i ∈ T, q i 0 ≠ q i 1)
    (same : ∀ i ∈ T, ∀ j ∈ T, ∀ n n', q i n = j → q j n' = i → n = n') : 4 ≤ #T := by
  by_contra h
  obtain ⟨b, hb⟩ : ∃ b, q v 0 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, q v 1 = c := ⟨_, rfl⟩
  have mb : b ∈ T := hb ▸ closed v hv 0
  have mc : c ∈ T := hc ▸ closed v hv 1
  have vb : v ≠ b := hb ▸ (ne v hv 0).symm
  have vc : v ≠ c := hc ▸ (ne v hv 1).symm
  have bc : b ≠ c := hb ▸ hc ▸ two v hv
  have sub : {v, b, c} ⊆ T := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have card : #({v, b, c} : Finset V) = 3 := card_eq_three.mpr ⟨v, b, c, vb, vc, bc, rfl⟩
  have e : {v, b, c} = T := eq_of_subset_of_card_le sub (by omega)
  have all : ∀ x ∈ T, x = v ∨ x = b ∨ x = c := fun x hx => by
    rw [← e] at hx
    simpa using hx
  have h1 : q b 1 = c := by
    rcases all _ (closed b mb 1) with h' | h' | h'
    · exact absurd (same v hv b mb 0 1 hb h') (by decide)
    · exact absurd h' (ne b mb 1)
    · exact h'
  have h2 : q c 0 = b := by
    rcases all _ (closed c mc 0) with h' | h' | h'
    · exact absurd (same v hv c mc 1 0 hc h') (by decide)
    · exact h'
    · exact absurd h' (ne c mc 0)
  exact absurd (same b mb c mc 1 0 h1 h2) (by decide)

/-- The functions which are constant along the edges and vanish outside `S`. -/
theorem quarter (S : Finset V) (q : V → Fin 2 → V) (ne : ∀ i ∈ S, ∀ n, q i n ≠ i)
    (two : ∀ i ∈ S, q i 0 ≠ q i 1)
    (same : ∀ i ∈ S, ∀ j ∈ S, ∀ n n', q i n = j → q j n' = i → n = n')
    (K : Submodule ℝ (V → ℝ)) (off : ∀ f ∈ K, ∀ v, v ∉ S → f v = 0)
    (edge : ∀ f ∈ K, ∀ i ∈ S, ∀ n, f (q i n) = f i) : 4 * finrank ℝ K ≤ #S := by
  classical
  let F : V → K → ℝ := fun v f => f.1 v
  have hoff : ∀ v, v ∉ S → F v = 0 := fun v hv => funext fun f => off f.1 f.2 v hv
  have hedge : ∀ i ∈ S, ∀ n, F (q i n) = F i := fun i hi n =>
    funext fun f => edge f.1 f.2 i hi n
  let X := (S.image F).erase 0
  have fiber : ∀ x ∈ X, 4 ≤ #{w ∈ S | F w = x} := by
    intro x hx
    obtain ⟨h0, hx⟩ := mem_erase.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have inS : ∀ i ∈ ({w ∈ S | F w = F v} : Finset V), i ∈ S := fun i hi => (mem_filter.mp hi).1
    refine four_le _ q v (mem_filter.mpr ⟨hv, rfl⟩) ?_ (fun i hi => ne i (inS i hi))
      (fun i hi => two i (inS i hi)) fun i hi j hj => same i (inS i hi) j (inS j hj)
    intro i hi n
    have e : F (q i n) = F v := (hedge i (inS i hi) n).trans (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨?_, e⟩
    by_contra h
    exact h0 (e ▸ hoff _ h)
  have count : 4 * #X ≤ #S := by
    calc 4 * #X = ∑ x ∈ X, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ X, #{w ∈ S | F w = x} := sum_le_sum fiber
      _ ≤ ∑ x ∈ S.image F, #{w ∈ S | F w = x} :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = #S := (card_eq_sum_card_fiberwise fun v hv => mem_image_of_mem F hv).symm
  have choice : ∀ x : X, ∃ v, F v = x.1 := fun x => by
    obtain ⟨v, _, h⟩ := mem_image.mp (mem_erase.mp x.2).2
    exact ⟨v, h⟩
  choose r hr using choice
  let L : K →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f x => f.1 (r x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    funext v
    change F v f = 0
    by_cases h0 : F v = 0
    · rw [h0]; rfl
    have hv : v ∈ S := by
      by_contra h
      exact h0 (hoff v h)
    have hx : F v ∈ X := mem_erase.mpr ⟨h0, mem_image_of_mem F hv⟩
    have := hr ⟨F v, hx⟩
    exact (congrFun this f).symm.trans (congrFun hf ⟨F v, hx⟩)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
