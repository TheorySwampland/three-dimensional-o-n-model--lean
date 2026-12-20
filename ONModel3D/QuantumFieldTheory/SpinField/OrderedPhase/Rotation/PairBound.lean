module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Kernel
public import NonzeroQFT.HankelBump
import Mathlib.MeasureTheory.Integral.Prod

/-! Two unit bumps with centers separated by at least four radii.
Every contributing displacement has norm at least half the distance
between the centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

variable {C : Point 2 → ℝ} {B r : ℝ} {z : Point 2} {f g : RealTest}

theorem norm_bump_integrand_le (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, ‖C x‖ ≤ B / ‖x‖)
    (hr : 0 < r) (hz : 4 * r ≤ ‖z‖) (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r) :
    ∀ᵐ p : Point 2 × Point 2 ∂volume,
      ‖f p.1 * g p.2 * C (p.2 - p.1)‖ ≤ f p.1 * g p.2 * (2 * B / ‖z‖) := by
  filter_upwards [quasiMeasurePreserving_displacement.ae hb] with p hp
  have hn := mul_nonneg (hf.nonneg p.1) (hg.nonneg p.2)
  rw [norm_mul,Real.norm_of_nonneg hn]
  by_cases hx : f p.1 = 0
  · simp [hx]
  by_cases hy : g p.2 = 0
  · simp [hy]
  have h₁ := Metric.mem_closedBall.mp (hf.support hx)
  have h₂ := Metric.mem_closedBall.mp (hg.support hy)
  have ht := dist_triangle4 z p.2 p.1 0
  rw [dist_zero_right,dist_comm z p.2,dist_eq_norm p.2 p.1] at ht
  have hpos : 0 < ‖z‖ := by linarith
  have hd : ‖z‖ / 2 ≤ ‖p.2 - p.1‖ := by linarith
  refine mul_le_mul_of_nonneg_left (hp.trans ?_) hn
  exact (div_le_div_of_nonneg_left hB (half_pos hpos) hd).trans_eq
    (by rw [div_div_eq_mul_div,mul_comm B])

theorem integrable_bump_pair (hm : AEStronglyMeasurable C volume)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, ‖C x‖ ≤ B / ‖x‖)
    (hr : 0 < r) (hz : 4 * r ≤ ‖z‖) (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r) :
    Integrable (fun p : Point 2 × Point 2 => f p.1 * g p.2 * C (p.2 - p.1)) := by
  have hi : Integrable (fun p : Point 2 × Point 2 => f p.1 * g p.2) :=
    f.integrable.mul_prod g.integrable
  exact (hi.mul_const (2 * B / ‖z‖)).mono'
    (hi.aestronglyMeasurable.mul (hm.comp_quasiMeasurePreserving quasiMeasurePreserving_displacement))
    (norm_bump_integrand_le hB hb hr hz hf hg)

theorem norm_bump_pair_le (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, ‖C x‖ ≤ B / ‖x‖)
    (hr : 0 < r) (hz : 4 * r ≤ ‖z‖) (hf : IsUnitBumpAt f 0 r) (hg : IsUnitBumpAt g z r) :
    ‖∫ p : Point 2 × Point 2, f p.1 * g p.2 * C (p.2 - p.1)‖ ≤ 2 * B / ‖z‖ := by
  have hi : Integrable (fun p : Point 2 × Point 2 => f p.1 * g p.2) :=
    f.integrable.mul_prod g.integrable
  refine (norm_integral_le_of_norm_le (hi.mul_const (2 * B / ‖z‖))
    (norm_bump_integrand_le hB hb hr hz hf hg)).trans_eq ?_
  rw [integral_mul_const,Measure.volume_eq_prod,integral_prod_mul,hf.mass,hg.mass,one_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
