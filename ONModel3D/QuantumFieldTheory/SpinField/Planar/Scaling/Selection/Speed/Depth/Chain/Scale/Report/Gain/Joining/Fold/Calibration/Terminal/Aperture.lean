module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compress only to the last occupied level and pay for its depth using the recorded slot volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Critical (Spacing)
open Spherical.Atlas (Space)
open Frozen.Native (slots start level level_cost le_level)
open Frozen.Native.Anchor (fit focus Fits)
open Network.Flow (Frame)
open Network.Flow.Slot (scale)
open Fair (SlotIndex degree volume)
open Real (log)
open Acceleration.Register (Geometry width_real)

variable {κ : Type} {F : Frame κ} {L : Finset SlotIndex}
    {B D : ℝ} {v : Site} {l n : ℕ}

def fixedCost (F : Frame κ) (m l : ℕ) (H r u B : ℝ) :=
  max 0 (((l:ℝ)+1)*log F.ratio.val + log (factor m H r u B) + log (16/r))

def spanCost (F : Frame κ) (m l n : ℕ) (H r u B : ℝ)
    (W : Finset Site) (L : Finset SlotIndex) :=
  fixedCost F m l H r u B + n*log 2 +
    ((W.card:ℝ) + volume L) * (1 + log (width m))

theorem pitch_log (m j ℓ : ℕ) (s : Spacing) (hr : 0 < r) (v : Site) (z : Space) :
    log (1 / (focused m j ℓ s hr v z).pitch 0) =
      -log s.val + log (16/r) + j*log (width m) := by
  have hs : 0 < s.val := s.property
  have hn := (pow_pos (inv_pos.mpr (width_real m)) j).ne'
  have hp := mul_ne_zero hr.ne' hn
  rw [focused_zero,one_div,Real.log_inv,Real.log_div (mul_ne_zero hs.ne' hp) (by norm_num),
    Real.log_mul hs.ne' hp,Real.log_mul hr.ne' hn,Real.log_pow,
    Real.log_inv,Real.log_div (by norm_num) hr.ne']
  ring

theorem choose_focus (F : Frame κ) (g : Geometry m H r u δ)
    (hF : 1 < F.ratio.val) (hB : 0 < B) (l : ℕ)
    (h : Confined m v (slots (S ∪ W) L) (diameter m H n W L)) :
    ∃ k ≥ l,
      Fits m (level L) u r (slots (S ∪ W) L) (focus m (level L) r (scale F k) v) B ∧
      ∀ (ℓ : ℕ) (z : Space) (D : ℝ), 0 < D → D ≤ 1 →
        max 0 (log (D / (focused m (level L) ℓ (scale F k) g.step v z).pitch 0)) ≤
          spanCost F m l n H r u B W L := by
  have hd : 0 ≤ diameter m H n W L := by
    have hh := g.positive
    unfold diameter
    positivity
  obtain ⟨k,hk,_,hf,hs⟩ := choose_scale F hF (add_nonneg (mul_nonneg g.step.le hd) g.radius) hB l
  refine ⟨k,hk,fit g.step g.radius hd ?_ h hf,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact Nat.zero_le _
    exact le_level hi
  intro ℓ z D hD hd'
  have hb : 0 ≤ log (width m) := Real.log_nonneg
    (by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  have hp := (focused m (level L) ℓ (scale F k) g.step v z).positive_pitch 0
  refine max_le ?_ ((Real.log_le_log (div_pos hD hp)
    (div_le_div_of_nonneg_right hd' hp.le)).trans ?_)
  · have hy : 0 ≤ log 2 := Real.log_nonneg one_le_two
    have hx : 0 ≤ fixedCost F m l H r u B := le_max_left ..
    unfold spanCost
    positivity
  rw [pitch_log]
  have hc := diameter_log g.positive.le g.step.le g.radius hB m n W L
  have he : (level L:ℝ) ≤ W.card+(volume L:ℝ) :=
    (Nat.cast_le.mpr (level_cost L)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht : ((l:ℝ)+1)*log F.ratio.val + log (factor m H r u B) + log (16/r) ≤
      fixedCost F m l H r u B := le_max_right ..
  unfold spanCost
  linarith only [hs,hc,ht,mul_le_mul_of_nonneg_right he hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
