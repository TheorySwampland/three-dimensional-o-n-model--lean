module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import NonzeroQFT.SpectralPacketOrbit
public import NonzeroQFT.RegularityBump
import Mathlib.MeasureTheory.Constructions.Pi

/-! Averaging the unit bump over signed coordinate permutations gives
invariance under all native mirrors. Both the support radius in the
supremum norm and the pointwise bound are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (CubicLabel IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest unitBumpTest_le)

theorem cubic_preserving (a : CubicLabel) : MeasurePreserving a.pointEquiv volume volume := by
  let s (i : Fin 3) (t : ℝ) := if a.2 i then -t else t
  have hs (i : Fin 3) : MeasurePreserving (s i) := by
    by_cases h : a.2 i = true
    · simpa only [s,h,↓reduceIte] using Measure.measurePreserving_neg (volume : Measure ℝ)
    · rw [show s i = id by funext t; simp [s,h]]
      exact MeasurePreserving.id _
  have he : ⇑a.pointEquiv = (fun x i => s i (x i)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) a.1).symm := by
    funext x i
    rw [CubicLabel.pointEquiv_apply]
    rfl
  rw [he]
  exact (volume_preserving_pi hs).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) a.1).symm

theorem cubic_norm (a : CubicLabel) (x : Point 2) : ‖a.pointEquiv x‖ = ‖x‖ := by
  have he (i : Fin 3) : ‖a.pointEquiv x i‖ = ‖x (a.1 i)‖ := by
    rw [CubicLabel.pointEquiv_apply]
    split <;> simp
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => (he i).trans_le (norm_le_pi_norm _ _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro i
    obtain ⟨j,rfl⟩ := a.1.surjective i
    exact (he j).symm.trans_le (norm_le_pi_norm _ _)

theorem cubic_isometry (a : CubicLabel) : Isometry a.pointEquiv := by
  refine isometry_iff_dist_eq.mpr fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, cubic_norm]

def cubicBump (r : ℝ) (hr : 0 < r) : RealTest :=
  (Fintype.card CubicLabel : ℝ)⁻¹ • ∑ a : CubicLabel, a.orbitProbe (unitBumpTest 0 r hr)

theorem cubicBump_apply (r : ℝ) (hr : 0 < r) (x : Point 2) :
    cubicBump r hr x = (Fintype.card CubicLabel : ℝ)⁻¹ *
      ∑ a : CubicLabel, unitBumpTest 0 r hr (a.pointEquiv x) := by
  simp only [cubicBump, smul_apply, smul_eq_mul, sum_apply, CubicLabel.orbitProbe_apply]

theorem isUnitBumpAt_cubicBump (r : ℝ) (hr : 0 < r) :
    IsUnitBumpAt (cubicBump r hr) 0 r := by
  have hu := isUnitBumpAt_unitBumpTest 0 r hr
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [cubicBump_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hu.nonneg _)
  · have hmass (a : CubicLabel) : (∫ x, unitBumpTest 0 r hr (a.pointEquiv x)) = 1 :=
      ((cubic_preserving a).integral_comp a.pointEquiv.toHomeomorph.measurableEmbedding
        (unitBumpTest 0 r hr)).trans hu.mass
    simp_rw [cubicBump_apply]
    rw [integral_const_mul, integral_finsetSum _
      (f := fun (a : CubicLabel) x => unitBumpTest 0 r hr (a.pointEquiv x)) (fun a _ =>
      (cubic_preserving a).integrable_comp_of_integrable (unitBumpTest 0 r hr).integrable)]
    simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)
  · intro x hx
    by_contra h
    apply hx
    rw [cubicBump_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    by_contra ha
    apply h
    simpa only [Metric.mem_closedBall, dist_zero_right, cubic_norm] using hu.support ha

theorem cubicBump_le (r : ℝ) (hr : 0 < r) (y : Point 2) :
    cubicBump r hr y ≤ 8 / volume.real (Metric.closedBall (0 : Point 2) r) := by
  rw [cubicBump_apply, inv_mul_le_iff₀ (by positivity)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun (a : CubicLabel) _ =>
      unitBumpTest_le 0 r hr (a.pointEquiv y)

theorem cubicBump_invariant (r : ℝ) (hr : 0 < r) (a : CubicLabel) (x : Point 2) :
    cubicBump r hr (a.pointEquiv x) = cubicBump r hr x := by
  rw [cubicBump_apply, cubicBump_apply]
  congr 1
  refine Fintype.sum_equiv a.orbitLabelEquiv _ _ fun q => ?_
  change unitBumpTest 0 r hr (q.pointEquiv (a.pointEquiv x)) =
    unitBumpTest 0 r hr ((a.precompose q).pointEquiv x)
  rw [CubicLabel.pointEquiv_precompose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
