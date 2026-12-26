module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Incidence

/-! The set of angles affected by a rotation has bounded forward and reverse multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open Finset

variable [Fintype E] [DecidableEq V] [DecidableEq E] {p : Bool} {i j : Side E}

theorem mem_near : j ∈ near G p i ↔ same G p i j := by simp [near]

theorem near_comm : j ∈ near G p i ↔ i ∈ near G p j := by
  rw [mem_near, mem_near, same_comm]

theorem self_mem_near (G : Graph N V E) (p : Bool) (i : Side E) : i ∈ near G p i :=
  mem_near.mpr (same_refl G p i)

omit [DecidableEq E] in
theorem incident_cover (G : Graph N V E) (x : V) :
    Elevate.Covers G {x} (incident G x) := by
  intro e he
  simpa only [incident, mem_filter, mem_univ, true_and, mem_singleton] using he

theorem near_card (hd : Fill.Degree G) (p : Bool) (i : Side E) : (near G p i).card ≤ 12 := by
  cases p
  · have hs : near G false i ⊆ {i.1} ×ˢ (univ : Finset Bool) := by
      intro j hj
      simp only [mem_near, same, Bool.false_eq_true, ite_false] at hj
      exact mem_product.mpr ⟨mem_singleton.mpr hj.symm, mem_univ _⟩
    exact (card_le_card hs).trans (by simp)
  · have he : near G true i = at_site G (corner G.u G.v i) := by
      ext j
      simp only [mem_near, same, ite_true, at_site, mem_filter, mem_univ, true_and]
      exact eq_comm
    rw [he]
    exact at_site_card hd _

theorem sum_near (hd : Fill.Degree G) (p : Bool) {f : Side E → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i, ∑ j ∈ near G p i, f j) ≤ 12 * ∑ i, f i := by
  simp only [near, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he (i : Side E) : (if same G p i j then f j else 0) =
      if same G p j i then f j else 0 := by simp only [same_comm G p i j]
  simp only [he]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card hd p j) (hf _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
