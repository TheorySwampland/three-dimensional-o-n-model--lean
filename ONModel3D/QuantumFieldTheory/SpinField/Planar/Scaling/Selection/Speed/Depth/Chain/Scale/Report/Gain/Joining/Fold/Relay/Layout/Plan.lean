module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One placement estimate supplies an entire finite arm. The last
template is retained even when the arm has no transitions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

structure Plan (m N j B n : ℕ) (p : Site) (R ρ τ b r : Spacing) : Prop where
  ratio : b.val = B
  step : 64 ≤ R.val*b.val
  zone : ∀ i ≤ n, Zone m N j p R ρ τ (level b r i)

variable {m N j B n i : ℕ} {p : Site} {R ρ τ b r : Spacing}

theorem plan (hm : 1 < width m) (hN : 1 ≤ N)
    (hR : R.val ≤ 1/4096) (hρ : 64*ρ.val ≤ R.val) (hτ : τ.val ≤ 1)
    (hb : b.val = B) (hd : 64 ≤ R.val*b.val) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Site, ‖p‖ ≤ (width m:ℝ) →
      ∀ (n : ℕ) (r : Spacing), (j:ℝ)^(4*N+8) ≤ r.val →
        (level b r n).val ≤ C*(width m:ℝ)^j → Plan m N j B n p R ρ τ b r := by
  have ha : 1 ≤ b.val :=
    (show (1:ℝ) ≤ 64 by norm_num).trans (hd.trans
      (mul_le_of_le_one_left b.property.le (by linarith only [hR])))
  filter_upwards [available hm hN hR hρ hτ C] with j hj p hp n r hl hu
  refine ⟨hb,hd,fun i hi => hj p hp _ (hl.trans ?_) (le_trans ?_ hu)⟩
  · exact le_mul_of_one_le_left r.property.le (one_le_pow₀ ha)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hi) r.property.le

namespace Plan

variable (h : Plan m N j B n p R ρ τ b r)

include h

theorem start : Zone m N j p R ρ τ r := by
  simpa only [level_zero] using h.zone 0 (Nat.zero_le _)

theorem large : 32 ≤ b.val :=
  (show (32:ℝ) ≤ 64 by norm_num).trans (h.step.trans
    (mul_le_of_le_one_left b.property.le (by linarith only [h.start.small])))

theorem grow (i : ℕ) :
    64*(level b r i).val ≤ R.val*(level b r (i+1)).val := by
  rw [level_next,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.step (level b r i).property.le

theorem expand (i : ℕ) :
    4*height R (level b r i) ≤ height R (level b r (i+1)) :=
  larger ((show (4:ℝ) ≤ 32 by norm_num).trans h.large) R r i

theorem fit (L i : ℕ) : 3*(width L*height R (level b r i)) ≤ 4*wall L B R r i :=
  aligned h.ratio h.start.radial L i

theorem wall_pos (L : ℕ) (hi : i ≤ n) : 0 < wall L B R r i := by
  have eh := (h.zone i hi).placed.room.minimum
  have he := h.fit L i
  have hw := (Nat.le_mul_of_pos_left (height R (level b r i)) (width_pos L))
  omega

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
