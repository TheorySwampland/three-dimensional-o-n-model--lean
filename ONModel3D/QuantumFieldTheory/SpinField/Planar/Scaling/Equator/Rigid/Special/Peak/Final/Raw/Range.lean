module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite response range follows from a common bound on all
angular scales and the radius of the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Source.Motion
open Final.Moment (depth)
namespace Tile

variable {P : Tile}

theorem U_lower (e : Patch P B) : 1 ≤ U P.s P.center P.u := by
  have h := e.radial_pos
  rw [Source.Motion.U,le_div_iff₀ (by positivity),one_mul,Source.Motion.D]
  exact add_le_add_right (mul_le_of_le_one_left h.le (pow_le_one₀ e.time.1 e.time.2)) _

theorem J_le (e : Patch P B) : J P.s P.center P.u ≤ U P.s P.center P.u := by
  have h := e.radial_pos
  have hu := e.time.1
  apply div_le_div_of_nonneg_left (D_pos e.curve.le _).le (by positivity)
  rw [sq]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu e.time.2) h.le) _

namespace Band

variable (h : Band P K) (e : Patch P B) (hs : B = Source.Gate.scale P.t P.s P.u P.center)
include h e hs

theorem scale_lower : Source.Gate.width P.s ≤ B := by
  rw [hs,Source.Gate.scale]
  exact (le_mul_of_one_le_left (width_pos e.curve).le (one_le_exp h.time.1)).trans
    (le_mul_of_one_le_right (mul_pos (exp_pos _) (width_pos e.curve)).le (U_lower e))

theorem scale_inv : B⁻¹ ≤ K :=
  (inv_le_inv₀ e.unit (width_pos e.curve)).mpr (scale_lower h e hs) |>.trans h.width_inv

theorem sample_depth : depth (Patch.mark P B) ≤ 1+K^2 := by
  have hf : exp P.t*J P.s P.center P.u/B ≤ K := by
    rw [div_le_iff₀ e.unit,hs,Source.Gate.scale]
    have hw := (inv_le_iff_one_le_mul₀ (width_pos e.curve)).mp h.width_inv
    linarith only [mul_le_mul_of_nonneg_left hw
        (mul_pos (exp_pos P.t) (U_pos e.curve.le P.center P.u)).le,
      mul_le_mul_of_nonneg_left (J_le e) (exp_pos P.t).le]
  unfold depth Patch.mark
  rw [sample,show P.source 0 = P.center by simp [source],moving,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr e.unit).le,Real.norm_eq_abs,abs_neg,
    abs_of_pos (mul_pos (exp_pos _) (J_pos e.curve.le _ e.time.1)),← mul_assoc,
    inv_mul_eq_div,sq]
  exact add_le_add_right (mul_le_mul hf h.center (norm_nonneg _) h.positive.le) _

theorem range {M : ℝ} (hm : log (exp 1 * (1+K^3)) ≤ M) :
    Range B (Source.Gate.width P.s) (Profile.span P.s) P.originAt (Patch.mark P B) M := by
  have hp := h.positive
  have hq : 1+K^2 ≤ exp 1 * (1+K^3) :=
    (add_le_add_right (pow_le_pow_right₀ h.unit (by decide : 2 ≤ 3)) 1).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp (by norm_num)))
  have hk : K ≤ 1 + K^2 := by
    rw [sq]
    linarith only [le_mul_of_one_le_right hp.le h.unit]
  have hl {a : ℝ} (ha : 0 < a) (ht : a ≤ 1+K^2) : log a ≤ M :=
    (log_le_log ha (ht.trans hq)).trans hm
  have hw := width_pos e.curve
  refine ⟨e.unit,⟨hw,h.width_bounds.2⟩,Profile.span_one e.curve,
    (half_le_self hw.le).trans (scale_lower h e hs),abs_le.mpr ⟨?_,?_⟩,?_,?_,?_,?_⟩
  · have hh := hl (inv_pos.mpr e.unit) ((scale_inv h e hs).trans hk)
    rw [log_inv] at hh
    exact neg_le.mp hh
  · exact (log_le_log e.unit (hs.le.trans h.scale_upper)).trans hm
  · rw [← log_inv]
    exact hl (inv_pos.mpr hw) (h.width_inv.trans hk)
  · exact hl (one_pos.trans_le (Profile.span_one e.curve))
      (h.span_le.trans (le_add_of_nonneg_left zero_le_one))
  · exact hl (by unfold depth; positivity) (h.source_depth e)
  exact hl (by unfold depth; positivity) (sample_depth h e hs)

end Band
end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
