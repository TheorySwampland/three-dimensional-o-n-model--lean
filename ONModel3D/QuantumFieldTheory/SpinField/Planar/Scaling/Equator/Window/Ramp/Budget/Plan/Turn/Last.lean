module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Active

/-! At the last level there are no true observations left unless some
block has survived. Add all unused magnetic readings on the former event
and charge the complete candidate budget on the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open Trial.Magnetic (Entry old fresh old_fresh)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    {H : Finset Entry → ℝ} {P : Finset Label} {D : Finset Entry} {J : ℝ}
    {c : Site} (ω : t.Ω U)

theorem terminal_subset {z : t.Stops U} (hz : ¬(t.alive t.f z).Nonempty) :
    t.stage ω t.f ∅ z ⊆ fresh (t.complete U ω z) := by
  intro a ha
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
  have he : (z b).val < t.f :=
    lt_of_not_ge fun h => hz ⟨b,(t.mem_alive ..).mpr h⟩
  simp only [notMem_empty,ite_false,response,ite_eq_left he,trialAt] at hb
  exact image_mono _ (singleton_subset_iff.mpr (t.mem_complete.mpr ⟨b,he,rfl⟩)) hb

theorem terminal (hs : Submodular H) (hu : U ⊆ move c (box (2*R))) (hj : 0 ≤ J)
    (h : ∀ z, t.value ω H (old P) D t.f z ≤ J) :
    (∫ z, t.value ω H (old P) D t.f z ∂t.exits U) ≤
      (∫ z, cmi H (old P) D (fresh (t.complete U ω z)) ∂t.exits U) +
        343 * N^(-epsilon t.α) * J := by
  let S : Set (t.Stops U) := {z | (t.alive t.f z).Nonempty}
  have hp (z : t.Stops U) : t.value ω H (old P) D t.f z ≤
      cmi H (old P) D (fresh (t.complete U ω z)) + S.indicator (fun _ => J) z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact le_add_of_nonneg_of_le (hs.cmi_nonneg_of_disjoint (old_fresh ..)) (h z)
    rw [Set.indicator_of_notMem hz,add_zero]
    exact hs.cmi_mono (Subset.refl _) (t.terminal_subset ω hz) (old_fresh ..)
  have he := integral_mono (μ := t.exits U) Integrable.of_finite Integrable.of_finite hp
  rw [integral_add .of_finite .of_finite,integral_indicator (Set.to_countable S).measurableSet,
    setIntegral_const,smul_eq_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (t.terminal_probability hu) hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
