module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Model
import Mathlib.Tactic.Linarith

/-! The common profile suffices outside the core, and the first score controls its entire center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

variable {F E : Set ℂ} {e : Bool} {f g : Frame}

abbrev K : ℝ := 1000000000000
abbrev length : ℝ := 1/100

theorem outside (hw : w ∈ tiny) (hr : r ∈ widths) (hj : j^2 = 1)
    (ht : |t-(d+j*r)| ≤ w) (hx : ‖x‖ = 1)
    (hl : ‖x-axis t s‖ < length) (hh : K*w < ‖x-axis t s‖) :
    ¬Shade d s r w x := by
  intro hd
  have h₀ := (chord_le s t _).trans ht
  have hn : 10*w < ‖x - axis (d+j*r) s‖ := by
    have he := norm_sub_le_norm_sub_add_norm_sub x (axis (d+j*r) s) (axis t s)
    rw [norm_sub_rev (axis (d+j*r) s)] at he
    unfold K at hh
    linarith only [hw.1,hh,he,h₀]
  have hp : ‖x-axis (d+j*r) s‖ ≤ 1/50 := by
    unfold length at hl
    linarith only [hw.2,hl,h₀,norm_sub_le_norm_sub_add_norm_sub x (axis t s) (axis (d+j*r) s)]
  have hs := separate hr d s
  have he := norm_sub_le_norm_sub_add_norm_sub (axis (d+r) s) x (axis (d-r) s)
  rw [norm_sub_rev _ x] at he
  rcases hd.located hx hw.1 hr with hi|hi <;>
    rcases sq_eq_one_iff.mp hj with hj'|hj' <;>
    simp only [hj',one_mul,neg_one_mul,← sub_eq_add_neg] at hp hn <;>
    linarith only [hw.2,he,hs,hi,hn,hp]

theorem central (hw : w ∈ tiny) (hr : r ∈ widths)
    (h : Span d a u w) (hf : Fits e d s a u r w F) (he : Fits e d s a u r w E)
    (hb : Bend f g b b K w)
    (h₁ : ∀ y, f.score b y = amount e r a (s+u) y)
    (h₂ : ∀ y, g.score b y = amount e r a (s-u) y)
    (hy : ‖stereo z - f.base‖ ≤ K*w) :
    (K^4*w^2 < f.score b (stereo z) → z ∈ face e F E) ∧
    (f.score b (stereo z) < -(K^4*w^2) → z ∉ face e E F) := by
  by_cases hx : Shade d s r w (stereo z)
  · have ha := h.score hw hr hx (stereo_unit _) e
    rw [← h₁,abs_le] at ha
    unfold K
    constructor <;> intro hh <;> exfalso <;>
      linarith only [ha.1,ha.2,hh,sq_nonneg w]
  have hv := signs hr hx hf he
  rw [← h₁,← h₂] at hv
  have hn := (abs_le.mp (score_gap hb hw (stereo_unit z) hy)).1
  unfold K at hn ⊢
  constructor
  · exact fun hh => hv.1 (.inl (by linarith only [hh,sq_nonneg w]))
  exact fun hh => hv.2 ⟨by linarith only [hh,sq_nonneg w],by linarith only [hh,hn,sq_nonneg w]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
