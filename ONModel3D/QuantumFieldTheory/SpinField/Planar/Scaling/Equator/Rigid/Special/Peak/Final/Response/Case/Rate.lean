module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Motion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the price of moving the final aperture before returning to
the original units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}


namespace Motion

variable (h : Motion τ M B σ m)
include h

theorem comparison_gain :
    (horizon τ M)^(101+4*m) * (aperture τ M B)^(σ/4) ≤ (B^2)⁻¹ := by
  have hb := zero_lt_one.trans_le h.unit
  rw [← exp_log (pow_pos hb 2),← exp_neg,log_pow,Nat.cast_ofNat,
    rpow_def_of_pos h.positive_aperture,horizon,← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  have he := mul_le_mul_of_nonneg_right h.log_upper (by linarith only [h.gain] : 0 ≤ σ/4)
  have hv := mul_le_mul_of_nonneg_right h.reserve h.time
  unfold ratioCost at hv
  linarith only [hv,he,h.scale,h.small]

theorem scale_price (ha : 0 ≤ A) (hH : 1 ≤ H) (hu : 1 ≤ U)
    (hc : U ≤ horizon τ M) :
    a^2*A*(U^3*(H*horizon τ M))^m *
        (11*horizon τ M^101*aperture τ M B^(σ/4)) ≤
      11*A*H^m*a^2*(B^2)⁻¹ := by
  have hr := zero_le_one.trans h.radius
  have he := h.positive_aperture
  have hz := zero_le_one.trans hH
  have hy := zero_le_one.trans hu
  refine le_trans (b := 11*A*H^m*a^2*
    (horizon τ M^(101+4*m)*aperture τ M B^(σ/4))) ?_
    (mul_le_mul_of_nonneg_left h.comparison_gain (by positivity))
  calc
    _ ≤ a^2*A*(horizon τ M^3*(H*horizon τ M))^m *
        (11*horizon τ M^101*aperture τ M B^(σ/4)) := by gcongr
    _ = _ := by rw [pow_add,pow_mul]; ring

theorem allowed (hd : Range B ρ L c x (τ.b_f*M/100)) :
    allowance (B*L) ≤ horizon τ M := by
  have hl := zero_lt_one.trans_le hd.size
  have hb := zero_lt_one.trans_le h.unit
  rw [allowance,horizon,← log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne'
    (by positivity),log_exp,log_mul (by norm_num) (by positivity),log_pow,
    Nat.cast_ofNat,log_mul hb.ne' hl.ne']
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    h.scale,h.small,h.spacing,hd.wide]

theorem shortened (hℓ : 1 ≤ ℓ) (hs : ℓ^2 ≤ L)
    (hd : Range B 1 L c x (τ.b_f*M/100)) :
    shortCost ℓ ≤ horizon τ M := by
  have hl := zero_lt_one.trans_le hℓ
  rw [shortCost,horizon,← log_le_iff_le_exp (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,Nat.cast_ofNat,
    log_mul (by norm_num) hl.ne']
  have hh := (log_le_log (by positivity) hs).trans hd.wide
  rw [log_pow,Nat.cast_ofNat] at hh
  linarith only [hh,h.small,h.spacing,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

end Motion
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
