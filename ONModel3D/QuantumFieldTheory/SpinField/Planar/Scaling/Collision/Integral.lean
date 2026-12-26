module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope

/-! The square of the error on each compact set, as in ising-iii/vector.md.
The diagonal has measure zero, but off-diagonal pairs occupying a single
cell are included in the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation

variable {ν : State} {z : UnitFn} {Δ p : ℝ}

private theorem sq_diff {a b C D t : ℝ} (ht : 0 ≤ t)
    (ha : |a| ≤ C * (1 + t ^ (-p))) (hb : |b| ≤ D * (1 + t ^ (-p))) :
    ‖(a - b) ^ 2‖ ≤ (C + D)^2 * 2 * (1 + t ^ (-(2 * p))) := by
  have h := (abs_sub a b).trans (add_le_add ha hb)
  rw [← add_mul] at h
  have he : t ^ (-(2*p)) = (t ^ (-p))^2 := by
    rw [← Real.rpow_mul_natCast ht,Nat.cast_two]
    congr 1
    ring
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [mul_pow,he,mul_assoc ((C+D)^2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1 - t ^ (-p))]) (sq_nonneg _)

/-- Pointwise convergence away from the diagonal and one integrable
square majorant give local L² convergence along all positive spacings. -/
theorem localSquare_of_grid (hg : GridLimit ν z (powerKernel Δ))
    (hd : Dominated ν z p) (hp : 0 < p) (hp' : p < 3/2) : LocalSquare ν z Δ := by
  obtain ⟨C,_,hc⟩ := hd
  intro K hK
  let err := fun (a : Spacing) (u : Point 2 × Point 2) =>
    (grid ν z a u.1 u.2 - powerKernel Δ u.1 u.2) ^ 2
  let bound := fun (D : ℝ) (u : Point 2 × Point 2) =>
    (D+C)^2 * 2 * (1 + ‖u.1-u.2‖ ^ (-(2*p)))
  have hi (D : ℝ) : Integrable (bound D) (volume.restrict K) :=
    Integrable.const_mul (integrableOn_envelope (mul_pos two_pos hp) (by linarith only [hp']) hK) _
  have hm (a : Spacing) : AEStronglyMeasurable (err a) (volume.restrict K) := by
    have hm' : Measurable (fun u : Point 2 × Point 2 => powerKernel Δ u.1 u.2) := by
      unfold powerKernel radius
      fun_prop
    exact (((measurable_grid ν z a).sub hm').pow_const 2).aestronglyMeasurable
  have hlim (x y : Point 2) (hne : x ≠ y) :
      |powerKernel Δ x y| ≤ C * (1 + ‖x-y‖ ^ (-p)) :=
    le_of_tendsto (hg.tendsto_grid hne).abs (hc.mono fun _ ha => ha x y hne)
  have hb (a : Spacing) (D : ℝ)
      (ha : ∀ x y : Point 2, x ≠ y → |grid ν z a x y| ≤ D * (1 + ‖x-y‖ ^ (-p))) :
      ∀ᵐ u ∂volume.restrict K, ‖err a u‖ ≤ bound D u := by
    filter_upwards [ae_restrict_of_ae ae_ne] with u hu
    exact sq_diff (norm_nonneg _) (ha _ _ hu) (hlim _ _ hu)
  constructor
  · intro a
    refine (hi ((z a).val ^ 2)).mono' (hm a) (hb a _ fun x y _ => ?_)
    rw [grid,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν _).trans
        (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
  · have ht := tendsto_integral_filter_of_dominated_convergence
      (F := err) (f := fun _ => (0:ℝ)) (bound C) (Eventually.of_forall hm)
      (hc.mono fun a ha => hb a C ha) (hi C) (by
        filter_upwards [ae_restrict_of_ae ae_ne] with u hu
        simpa only [err,sub_self,zero_pow (by decide : 2 ≠ 0)] using
          ((hg.tendsto_grid hu).sub_const (powerKernel Δ u.1 u.2)).pow 2)
    rw [integral_zero] at ht
    exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
