module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Body
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single estimate in the working units, independent of the later
choice of the derivative order in the geometric exponent. -/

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

theorem Visit.global_bound (h : Visit F X w M a q₀ l) (hw : Widths w G T.Y.μ T.e d M)
    (hh : 5 ≤ d) (hd : Range 1 ρ L c x d) (hs : Shape 1 ρ L c (q r))
    (hD : 1 ≤ D) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w w.L) q r m D)
    (hb : DriftBound F a M H (slopeRate m) m) (hH : 1 ≤ H)
    (hJ : Suitable F 1 c J) (i : Fin 3) (hg : Test 1 x g)
    (hm : k+1 ≤ m) (v : Fin k → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |value F w q g J i r v| ≤
      a^2 * envelopeCost X D H * L^lengthPower T m *
        exp (spatialPower T * Balance.profile ρ c x) :=
  (h.wide hw hh hd hs hD hq hj hb hH hJ i hg hm v hv).trans
    (envelope_bound X hD hH hd.unit hd.size a c x)

theorem stretch (hB : 0 < B) (hp : 4*p ≤ K) (a : ℝ) :
    Unit.total a B p ^ 2 ≤ a^2 * (B^K + B^(-K)) := by
  rw [Unit.total,mul_pow,Unit.stretch,← exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
  rw [rpow_def_of_pos hB,rpow_def_of_pos hB]
  push_cast
  rcases le_total 0 (log B) with h|h
  · rw [abs_of_nonneg h]
    exact (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hp h] :
      2*(2*p*log B) ≤ log B*K)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_nonpos h]
  exact (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr h)] :
    2*(2*p*(-log B)) ≤ log B*(-K))).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem one_le_fee (hb : 0 < B) (hk : 0 < K) : 1 ≤ B^K + B^(-K) := by
  rcases le_total 1 B with h|h
  · exact (one_le_rpow h hk.le).trans (le_add_of_nonneg_right (rpow_nonneg hb.le _))
  exact (one_le_rpow_of_pos_of_le_one_of_nonpos hb h (neg_nonpos.mpr hk.le)).trans
    (le_add_of_nonneg_left (rpow_nonneg hb.le _))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
