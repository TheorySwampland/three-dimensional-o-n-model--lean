module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Grid
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift
import Mathlib.Data.Finset.NAry

/-! The two cell integrations in displacement coordinates. The support
of the outer sum lies in the difference of the two sampled supports,
so no bound on the lattice kernel is required at a fixed scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

theorem integrable_index (R : Scale) (u : Site → ℝ) (S : Finset Site)
    (hu : ∀ z ∉ S, u z = 0) : Integrable (fun x => u (index R x)) := by
  let b := Spectral.spacing R
  let F (z : Site) := (Critical.cell b z).indicator (fun _ => u z)
  have hi (z : Site) : Integrable (F z) := by
    have hm : MeasurableSet (Critical.cell b z) :=
      (measurableSet_singleton z).preimage (measurable_index R)
    have hp : 0 < (volume (Critical.cell b z)).toReal := by
      rw [Critical.volume_cell]
      exact pow_pos b.property _
    exact (integrable_indicator_iff hm).mpr (integrableOn_const (ENNReal.toReal_pos_iff.mp hp).2.ne)
  refine (integrable_finsetSum S (fun z _ => hi z)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single (index R x)]
  · exact Set.indicator_of_mem (show x ∈ Critical.cell b (index R x) from rfl) _
  · intro z _ hz
    exact Set.indicator_of_notMem (show x ∉ Critical.cell b z from fun h => hz (Eq.symm h)) _
  · intro hx
    exact (Set.indicator_of_mem (show x ∈ Critical.cell b (index R x) from rfl)
      (fun _ => u (index R x))).trans (hu _ hx)

theorem integral_index (R : Scale) (u : Site → ℝ) (S : Finset Site)
    (hu : ∀ z ∉ S, u z = 0) :
    (∫ x, u (index R x)) = R.val⁻¹ ^ 3 * ∑' z : Site, u z := by
  rw [← tsum_mul_left]
  exact integral_grid_real (Spectral.spacing R) u (integrable_index R u S hu)

theorem gridAverage_eq_tsum (R : Scale) (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (z : Point 2) :
    gridAverage R f g z =
      R.val⁻¹ ^ 3 * ∑' x : Site, f (samplePoint R x) * g (samplePoint R x + snap R z) := by
  refine integral_index R (fun x => f (samplePoint R x) * g (samplePoint R x + snap R z))
    (compactSample R f hf).support ?_
  intro x hx
  rw [← compactSample_apply R f hf x,Finsupp.notMem_support_iff.mp hx,zero_mul]

private def gridPairAt (K : Site → ℝ) (R : Scale) (f g : RealTest) (z : Site) : ℝ :=
  ∑' x : Site, f (samplePoint R x) * g (samplePoint R x + samplePoint R z) * K z

private theorem grid_pair_eq (K : Site → ℝ) (R : Scale) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (z : Point 2) :
    gridKernel K R z * gridAverage R f g z = R.val⁻¹ ^ 2 * gridPairAt K R f g (index R z) := by
  rw [gridKernel,gridAverage_eq_tsum R f g hf,gridPairAt,tsum_mul_right,snap]
  have hR := R.property.ne'
  field_simp

private theorem exists_grid_pair_window (K : Site → ℝ) (R : Scale) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    ∃ S : Finset Site, ∀ z ∉ S, gridPairAt K R f g z = 0 := by
  let S := Finset.image₂ (· - ·) (compactSample R g hg).support (compactSample R f hf).support
  refine ⟨S,fun z hz => ?_⟩
  have he (x : Site) : f (samplePoint R x) * g (samplePoint R x + samplePoint R z) * K z = 0 := by
    rw [← samplePoint_add,← compactSample_apply R f hf,← compactSample_apply R g hg]
    by_cases hx : x ∈ (compactSample R f hf).support
    · have hy : x + z ∉ (compactSample R g hg).support := by
        intro hy
        exact hz (Finset.mem_image₂.mpr ⟨x + z,hy,x,hx,add_sub_cancel_left x z⟩)
      rw [Finsupp.notMem_support_iff.mp hy,mul_zero,zero_mul]
    · rw [Finsupp.notMem_support_iff.mp hx,zero_mul,zero_mul]
  simp only [gridPairAt,he,tsum_zero]

theorem integrable_grid_pair (K : Site → ℝ) (R : Scale) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Integrable (fun z => gridKernel K R z * gridAverage R f g z) := by
  obtain ⟨S,hS⟩ := exists_grid_pair_window K R f g hf hg
  simp only [grid_pair_eq K R f g hf]
  exact (integrable_index R _ S hS).const_mul _

/-- Two cell volumes and the kernel's single factor of `R` give `R⁻⁵`. -/
theorem integral_grid_pair (K : Site → ℝ) (R : Scale) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ z, gridKernel K R z * gridAverage R f g z) =
      R.val⁻¹ ^ 5 * ∑' z : Site, ∑' x : Site,
        f (samplePoint R x) * g (samplePoint R x + samplePoint R z) * K z := by
  obtain ⟨S,hS⟩ := exists_grid_pair_window K R f g hf hg
  simp only [grid_pair_eq K R f g hf]
  rw [integral_const_mul,integral_index R _ S hS,← mul_assoc,← pow_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
