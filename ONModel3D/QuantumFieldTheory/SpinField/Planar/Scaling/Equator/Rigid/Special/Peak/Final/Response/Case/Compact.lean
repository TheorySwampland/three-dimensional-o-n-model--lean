module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Near
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local response depends polynomially on the shortened length,
uniformly in the original outer window. -/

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


theorem Visit.compact_bound (h : Visit F X w M a q₀ l) (hℓ : 1 ≤ ℓ)
    (hl : ℓ ≤ w.L) (hs : ShortShape 1 ℓ (q r)) (hD : 1 ≤ D)
    (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w ℓ) q r m D)
    (hb : DriftBound F a M H (slopeRate m) m) (hH : 1 ≤ H)
    (i : Fin 3) (hg : Test 1 x g)
    (hm : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |value F (shrink w ℓ) q g (fun _ => 1) i r v| ≤
      a^2 * nearCost X D H * ℓ^nearPower T m := by
  have he := h.near hℓ hl hs hD hq hj hb hH i hg hm v hv
  have hZ := zero_lt_one.trans_le X.unit
  have hw := zero_lt_one.trans_le hℓ
  have hi := zero_lt_one.trans_le (shortCost_one hℓ)
  have hh := zero_lt_one.trans_le hH
  have hc := amount_pos X hD
  have hu : 1 ≤ X.Z*4*ℓ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le X.unit (by norm_num)) hℓ
  refine he.trans ((mul_le_mul_of_nonneg_left (arcCost_bound T.n hu)
    (by positivity)).trans_eq ?_)
  rw [show (40:ℝ)*(index T.n+4) = exponent T.n from rfl,nearCost,nearPower,
    mul_rpow (show (0:ℝ) ≤ X.Z*4 by positivity) hw.le,rpow_add hw,
    show (6:ℝ)*m = ((6*m:ℕ):ℝ) by norm_cast,rpow_natCast,
    show shortCost ℓ = shortCost 1*ℓ^2 by unfold shortCost; ring]
  ring

theorem short_units (h : ShortShape B ℓ Ω) (hb : 0 < B) :
    ShortShape 1 (ℓ/B) (Unit.lengths B Ω) := by
  have he (y : Point 2) (hy : ‖y‖ ≤ 4*(ℓ/B)) : ‖B • y‖ ≤ 4*ℓ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_comm B,← le_div_iff₀ hb,mul_div_assoc]
    exact hy
  constructor
  · intro y hy
    rw [log_one,sub_zero]
    exact h.1 _ (he _ hy)
  intro y z hy hz hd
  have hu : dist (B • y) (B • z) = B*dist y z := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hb,dist_eq_norm]
  have hm := h.2 _ _ (he y hy) (he z hz) (hu.trans_le (mul_le_of_le_one_right hb.le hd))
  rw [hu,mul_div_cancel_left₀ _ hb.ne'] at hm
  rwa [Unit.lengths,Unit.lengths,sub_sub_sub_cancel_right,div_one]

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
