module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Component
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep the scalar singularity below thirteen quarters by using the actual small exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

open Equator.Quiet.Profile.Insertion

theorem Receiver.toll (h : Receiver F w S a q M l s)
    (hb : l ≤ b) (hd : S.data.T.margin*b = d) (hu : 8*d ≤ 1) (hc : 1 ≤ c)
    (hω : ω 0 = 0) :
    F.endpointCost S.data.P S.data.T S.data.C S.data.K (modulus S*c) S.data.σ
      a q M b d ω 0 ≤ Seam.toll S*a*c*exp (loss*s)*d^(-(13/4:ℝ)) := by
  have hp := h.prepared.positive.trans_le hb
  have hd' := S.data.T.margin_mul hp.le
  have hi : 0 < d := by linarith only [hd',hd,hp]
  have hv : d ≤ 1 := by linarith only [hu]
  have hm : 0 < S.data.T.margin := by linarith only [S.data.T.margin_ge]
  have ht := h.reference_at hb (by linarith only [hd',hd,hp,hv])
  rw [abs_div,abs_of_pos h.chain.size,div_le_iff₀ h.chain.size] at ht
  have hr : b⁻¹ = S.data.T.margin*d⁻¹ := by rw [← hd,mul_inv]; field_simp
  rw [hr] at ht
  have ha := h.chain.size
  have hx := h.slow
  have hh := S.data.exponent.2.trans S.data.T.E.test.small
  have h₁ : a*d^(-(3+q))+exp (-(M/8)) ≤ 2*a*d^(-(13/4:ℝ)) := by
    have hw := rpow_le_rpow_of_exponent_ge hi hv
      (by linarith only [hx,hh] : -(13/4:ℝ) ≤ -(3+q))
    have he := one_le_rpow_of_pos_of_le_one_of_nonpos hi hv
      (by norm_num : -(13/4:ℝ) ≤ 0)
    linarith only [h.chain.error,mul_le_mul_of_nonneg_left hw ha.le,
      mul_le_mul_of_nonneg_left he ha.le]

  have hc' := zero_le_one.trans hc
  have h₂ := component_pos S zero_le_one
  have h₃ := S.data.P.magnetic_pos
  have h₄ := S.data.field
  have h₅ : 0 ≤ S.data.Q := Source.Expansion.counter_nonneg ..
  have hy : d⁻¹*d^(-(3/4:ℝ)) ≤ d^(-(13/4:ℝ)) := by
    rw [← rpow_neg_one,← rpow_add hi]
    exact rpow_le_rpow_of_exponent_ge hi hv (by norm_num)
  unfold Frame.endpointCost Short.cost Seam.toll
  rw [Frame.correction_eq,Frame.position_zero,hω,Frame.coefficient,add_zero]
  conv_rhs => rw [add_mul,add_mul,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · have hj := mul_le_mul (component_le S hc) h₁ (by positivity) (mul_nonneg h₂ hc')
    refine hj.trans ?_
    have hq := one_le_exp (mul_nonneg loss_pos.le h.scale)
    exact (le_mul_of_one_le_right (by positivity) hq).trans_eq (by ring)
  have hk := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (reference_le S h.scale) (by positivity)) ha.le)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (mul_nonneg h₄ h₃.le)) (by positivity)).trans ?_
  have hg := mul_le_mul_of_nonneg_left hy (show 0 ≤
    S.B*S.data.P.magnetic*S.data.Q*S.data.T.margin*a*exp (loss*s) by positivity)
  exact (le_of_eq (by ring)).trans (hg.trans
    ((le_mul_of_one_le_right (by positivity) hc).trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
