module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Original
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Absolute control of the offset survives changes to the outer gates. -/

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


theorem Visit.offset (h : Visit F X w (M/2) a q₀ (Moment.small τ M 1))
    (hm : Motion τ M B T.Y.σ m) (hx : X.Z ≤ horizon τ M)
    (ha : w.a = (band τ M).a) (hu : w.u = (band τ M).u) (hv : w.v = (band τ M).v)
    (hl : w.L ≤ (band τ M).L)
    (hU : U ≤ horizon τ M) (hh : Height w c U (q r))
    (ht : ∀ y, ‖y‖ ≤ 4*w.L → |q r y| ≤ (M/2)/2 ∧ |q r y| ≤ log (horizon τ M))
    (hb : DriftBound F a (M/2) H (slopeRate m) m) (hH : 1 ≤ H)
    (hD : 1 ≤ D) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Limits B w.L D q r m) (hJ : ∀ z, |J z| ≤ 1)
    (i : Fin 3) (hg : Test B x g)
    (hk : k+1 ≤ m) (V : Fin k → E) (hV : ∀ i, ‖V i‖ ≤ 1) :
    |value F (Offset.widen w (aperture τ M B)) q g J i r V -
      value F w q g J i r V| ≤ shiftCost X D H * a^2 * (B^2)⁻¹ := by
  have hw : (horizon τ M)⁻¹ ≤ w.a := by rw [ha]; exact hm.inner_limit
  have hf := (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4)).trans hm.outer_limit
  have he : aperture τ M B ∈ Icc w.v w.u := by rw [hv,hu]; exact hm.comparison
  have hp : p ∈ Icc (0:ℝ) 1 :=
    ⟨X.p_range.1.le,X.p_range.2.trans (T.small.2.trans (by norm_num))⟩
  have hr := h.compare hh (local_drift hm.radius hH hb ht)
    (one_le_mul_of_one_le_of_one_le hH hm.radius) hD hq
    (hj.real hm.unit (zero_le_one.trans hD) w) hx (local_price hm.radius hp ht)
    hw hf he hm.cube hJ i hm.unit hg hk V hV
  exact hr.trans (hm.scale_price (amount_pos X hD).le hH hh.size hU)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
