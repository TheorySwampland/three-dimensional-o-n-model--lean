module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the fixed real segment the weighted pair controls a derivative with a loss of three small powers. The interpolation degree and all constants are independent of both holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


open Expansion (Estimate Taylor)
variable {X : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}

theorem estimate (hκ : 0 < κ) (hA : 30 ≤ A*κ) (hε : ε ∈ Ioc (0:ℝ) (1/1000)) :
    ∀ᶠ R : ℝ in atTop, ∀ {l : ℝ} {X : ℝ → ℝ} {Y : ℝ → ℝ → ℝ},
    0 < l → l ≤ R^(-A) → Series (R^(3*ε)*l^(-(14:ℝ))) X →
    (∀ r ∈ Icc l (R^(-A)), Series (R^(3*ε)*r^(-(14:ℝ))) (Y r)) →
    (∀ r ∈ Icc l (R^(-A)), ∀ t : ℝ, |t| ≤ 1/2 → |Y r t-X t| ≤ R^(3*ε)*r^κ) →
    (∀ t : ℝ, |t| ≤ 1/2 → |X t| ≤ R^(-4-8*ε)) →
    Taylor (2*R^(-4-5*ε)) X := by
  obtain ⟨D,hD,hd⟩ := remainder hκ
  have hp : 0 < A := pos_of_mul_pos_left (by linarith only [hA] : 0 < A*κ) hκ.le
  have h₁ : 3*ε+(-A)*(κ/2) < -4-5*ε := by linarith only [hA,hε.2]
  filter_upwards [eventually_ge_atTop (1:ℝ),post_estimate hε A,absorb h₁ D] with R hR ht he
  intro l X Y hl hb hx hy hE hX
  have hr := zero_lt_one.trans_le hR
  have hq := one_le_rpow hR (by linarith only [hε.1] : 0 ≤ 3*ε)
  have hw := rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hp.le)
  have h₂ : Estimate (R^(-4-5*ε)) (fun t => X t - Y (R^(-A)) t) := by
    refine (hd hl hb hw hq hx hy hE).mono ?_
    rw [← rpow_mul hr.le,mul_assoc,← rpow_add hr]
    exact he
  have hz := hy _ (right_mem_Icc.mpr hb)
  have h₃ : R^(3*ε)*(R^(-A))^(-(14:ℝ)) ≤ R^(1+14*A) := by
    rw [← rpow_mul hr.le,← rpow_add hr]
    exact rpow_le_rpow_of_exponent_le hR (by linarith only [hε.2])
  have h₄ : Estimate (R^(-4-5*ε)) (Y (R^(-A))) := by
    refine ht (hz.mono h₃) ?_
    intro t ht'
    have hh := hE _ (right_mem_Icc.mpr hb) t ht'
    rw [← rpow_mul hr.le,← rpow_add hr] at hh
    have hu := rpow_le_rpow_of_exponent_le hR (show 3*ε + -A*κ ≤ -4-8*ε by
      linarith only [hε.2,hA])
    linarith only [hh,hu,hX t ht',abs_sub_abs_le_abs_sub (Y (R^(-A)) t) (X t)]
  refine ⟨hx.differentiableAt,?_⟩
  have hi := h₂.add h₄ (hx.sub hz).differentiableAt hz.differentiableAt
  rw [two_mul]
  simpa only [Estimate,sub_add_cancel] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
