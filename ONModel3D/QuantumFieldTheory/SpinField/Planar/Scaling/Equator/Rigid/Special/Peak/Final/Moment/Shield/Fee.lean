module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordinary separation estimate pays for a bounded range of widths. Above that range the square root of the width yields any prescribed power using twice that power in the screen theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}
variable {z : Site} {x : Point 2} {ω : Point 2 → ℝ} {u w b l U K : ℝ} {n : ℕ}
variable {A r W : ℝ} {p : Point 2}

variable {m : ℕ} {C D : ℝ}

theorem short (h : Field F f g x) (hl : Small F l) (hp : Shield.Separation K n)
    (hn : (n:ℝ) ≤ l*exp F.t) (hz : 10^7*l ≤ ‖F.position z‖)
    (hu : Ends F z x f g ω u v a l U) (ha : 0 < a)
    (hw : 1 ≤ W) (hd : W ≤ D) (hc : 2*K*D^m ≤ C) : Bounds F z x f g ω u v a U W C m := by
  norm_num at hz
  refine from_split hu ⟨Frame.pairing h.free h.smooth h.first h.nonneg hp hn hl.many hz,
    Frame.pairing h.free h.smooth h.second (h.nonneg.trans h.inc) hp hn hl.many hz⟩ ha hp.pos.le ?_
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le hw) _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hw) hd _)
    (mul_nonneg zero_le_two hp.pos.le)).trans hc

theorem charge (K D r : ℝ) (hr : 0 < r) (hw : W = 10000*r^2)
    (hc : (K+2)*D*10000^m ≤ C) : (K+2)*(D/r^(2*m)) ≤ C/W^m := by
  have hp : 0 < W := by rw [hw]; positivity
  rw [le_div_iff₀ (pow_pos hp _),hw,mul_pow,← pow_mul,← mul_div_assoc,
    ← mul_assoc,mul_right_comm,div_mul_cancel₀ _ (pow_pos hr _).ne']
  exact hc

theorem split_width (hD : 1 ≤ D) (hw : 10000*D^2 ≤ W) :
    ∃ r ≥ D, W = 10000*r^2 := by
  have hd : 0 ≤ W := le_trans (by positivity) hw
  refine ⟨√(W/10000),?_,?_⟩
  · exact Real.le_sqrt_of_sq_le (by linarith only [hw])
  rw [Real.sq_sqrt (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
