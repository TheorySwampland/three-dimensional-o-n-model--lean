module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After multiplication by the first spatial moment, the same
summable kernel in the nearer distance dominates the two regimes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

variable {Y : ℝ}

def overall (C N ρ X : ℝ) := C * ρ^(-(1/100:ℝ)) * (4*N)^(3/2:ℝ) * X^(3/2:ℝ)

theorem loss (hr : ρ ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) (1/1000)) :
    weak δ ρ ^ 2 ≤ ρ^(-(1/100:ℝ)) := by
  rw [weak,← rpow_mul_natCast hr.1.le]
  exact rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by push_cast; linarith only [hd.2])

theorem overall_pos (hc : 1 ≤ C) (hn : 1 ≤ N) (hr : 0 < ρ) (hx : 1 ≤ X) :
    0 < overall C N ρ X := by
  have := zero_lt_one.trans_le hx
  have := zero_lt_one.trans_le hc
  have := zero_lt_one.trans_le hn
  unfold overall
  positivity

theorem inner_le (hc : 1 ≤ C) (hn : 1 ≤ N) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) (1/1000)) (hx : 1 ≤ X) (hy : 1 ≤ r)
    (hk : r ≤ k) (he : k ≤ 4*N*X) :
    k * (C*Scale.inner δ (weak δ ρ) k r) ≤ overall C N ρ X * r^(-3-δ) := by
  have h₁ := one_pos.trans_le hy
  have h₂ := h₁.trans_le hk
  have h₃ := one_pos.trans_le hc
  have h₄ := one_pos.trans_le hn
  have h₅ := one_pos.trans_le hx
  have h₀ : k*k^(8*δ)*r^δ ≤ (4*N)^(3/2:ℝ)*X^(3/2:ℝ) := by
    rw [← mul_rpow (by positivity : 0 ≤ 4*N) h₅.le]
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow h₁.le hk hd.1.le) (by positivity)).trans ?_
    rw [show k*k^(8*δ) = k^(1+8*δ) by rw [rpow_add h₂ 1,rpow_one],← rpow_add h₂]
    exact (rpow_le_rpow_of_exponent_le (hy.trans hk)
      (show 1+8*δ+δ ≤ 3/2 by linarith only [hd.2])).trans
        (rpow_le_rpow h₂.le he (by norm_num))
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (loss hr hd) h₀ (by positivity) (rpow_nonneg hr.1.le _)) h₃.le)
    (rpow_nonneg h₁.le (-3-δ))
  have hi : r^δ*r^(-3-δ) = r^(-(3:ℝ)) := by rw [← rpow_add h₁,show δ+(-3-δ) = -3 by ring]
  unfold Scale.inner overall
  rw [← hi]
  exact (le_of_eq (by ring)).trans (ht.trans_eq (by ring))

theorem outer_le (hc : 1 ≤ C) (hn : 1 ≤ N) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) (1/1000)) (hx : 1 ≤ X) (hy : 1 ≤ r) (hk : r ≤ k) :
    k * (C*Scale.outer δ (weak δ ρ) (4*X) k) ≤ overall C N ρ X * r^(-3-δ) := by
  have h₁ := one_pos.trans_le hy
  have h₂ := h₁.trans_le hk
  have h₃ := one_pos.trans_le hc
  have h₄ := one_pos.trans_le hn
  have h₅ := one_pos.trans_le hx
  have h₆ : (4*X)^(9/8:ℝ) ≤ (4*N)^(3/2:ℝ)*X^(3/2:ℝ) := by
    rw [← mul_rpow (by positivity : 0 ≤ 4*N) h₅.le]
    refine (rpow_le_rpow_of_exponent_le (by linarith only [hx] : 1 ≤ 4*X)
      (by norm_num : (9/8:ℝ) ≤ 3/2)).trans ?_
    exact rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
      (by linarith only [hn]) h₅.le) (by norm_num)
  have hj : k*k^(-4-2*δ) ≤ r^(-3-δ) := by
    rw [show k*k^(-4-2*δ) = k^(1+(-4-2*δ)) by rw [rpow_add h₂ 1,rpow_one]]
    exact (rpow_le_rpow_of_exponent_le (hy.trans hk)
      (show 1+(-4-2*δ) ≤ -3-δ by linarith only [hd.1])).trans
      (rpow_le_rpow_of_nonpos h₁ hk (by linarith only [hd.1]))
  have hu := hr.1
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul (loss hr hd) h₆ (by positivity) (by positivity)) h₃.le)
    hj (by positivity) (by positivity)
  unfold Scale.outer overall
  exact (le_of_eq (by ring)).trans (ht.trans_eq (by ring))

theorem long_le (hc : 1 ≤ C) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (hd : 0 < δ) (hk : 1 ≤ k) (he : (ρ⁻¹)^2 ≤ k) :
    k*(C*Scale.outer δ (weak δ ρ) 1 k) ≤ C*k^(-3-δ) := by
  have h₁ := one_pos.trans_le hc
  have h₂ := one_pos.trans_le hk
  have h₃ : weak δ ρ ^ 2 ≤ k^δ := by
    rw [weak,rpow_neg_eq_inv_rpow,← rpow_mul_natCast (inv_pos.mpr hr.1).le,mul_comm δ,
      rpow_natCast_mul (inv_pos.mpr hr.1).le]
    exact rpow_le_rpow (sq_nonneg _) he hd.le
  rw [Scale.outer,one_rpow,mul_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₃ (by positivity)) h₁.le) h₂.le).trans_eq ?_
  rw [← rpow_add h₂,mul_left_comm,show k*k^(δ+(-4-2*δ)) = k^(1+(δ+(-4-2*δ))) by
    rw [rpow_add h₂ 1,rpow_one]]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
