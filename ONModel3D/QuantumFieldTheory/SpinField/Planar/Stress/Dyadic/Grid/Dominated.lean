module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Signal

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Magnetic

/-! # Sub-Gaussian control of samples dominated by one lattice test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open scoped Topology ContDiff
open QFTInfra.CFT NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {b : Spacing} {f : RealTest} {B : ℝ}

theorem controlled_of_dominated (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : HasCompactSupport ⇑f)
    (hB : (∫ σ, Smoothing.scalar S z b f σ ^ 2 ∂ν.toMeasure) ≤ B)
    (g : RealTest) (y : Point 2) {c : ℝ} (hc : c ≠ 0)
    (hg : ∀ x : Point 2, |c * g (x - y)| ≤ f x) :
    Posterior.Controlled ν (Signal.rate (2 * B)) (max 2 (2 * B)) (c • sample z b g y) := by
  classical
  let s := (finite_position_support b hf).toFinset
  have hs (x : Site) (hx : x ∉ s) : f (position b x) = 0 := by
    by_contra he
    exact hx ((finite_position_support b hf).mem_toFinset.mpr he)
  have ht (x : Site) (hx : x ∉ s) : g (position b x - y) = 0 := by
    have hh := hg (position b x)
    rw [hs x hx, abs_nonpos_iff] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc
  let u := fun x : Site => b.val ^ 3 * (z b).val * f (position b x)
  let w := fun x : Site => b.val ^ 3 * (z b).val * (c * g (position b x - y))
  have ha (x) : |w x| ≤ u x := by
    have h₀ : 0 ≤ b.val ^ 3 * (z b).val :=
      mul_nonneg (pow_nonneg b.property.le _) (z b).property.le
    unfold w u
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (hg _) h₀
  have he : Smoothing.scalar S z b f = Signal.field s u 0 := by
    funext σ
    refine (ContactGrid.spin_evaluation hS z 0 hs σ).trans ?_
    exact Finset.sum_congr rfl fun x _ => by unfold u; ring
  have ho : c • sample z b g y = Signal.field s w 0 := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, sample_eq z b s y ht σ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by unfold w; ring!
  have hi := NonGaussian.Mesh.input_of_free hν
  have hu : spinForm ν s u ≤ 2 * B := by
    simp only [he, Signal.field_eq_weightedSpin] at hB
    have hh := (hi.symmetric.integral_weightedSpin_sq hi.reflected.stationary s u 0).ge.trans hB
    norm_num at hh
    linarith
  have hw : Signal.variance ν s w ≤ 2 * B := by
    refine le_trans ?_ hu
    apply Finset.sum_le_sum
    intro x _
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (mul_le_mul (ha x) (ha v) (abs_nonneg _) ((abs_nonneg _).trans (ha x)))
      (Threshold.twoPoint_nonneg hν _)
  let r := s.sup (fun x => ⌈‖x‖⌉₊)
  have hr : s ⊆ box r := fun x hx => mem_box_norm.mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup (f := fun v => ⌈‖v‖⌉₊) hx)))
  rw [ho]
  exact Posterior.controlled_field hν hw hr (Or.inl rfl) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
