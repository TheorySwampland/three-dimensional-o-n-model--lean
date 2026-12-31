module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Score
import Mathlib.Tactic.Linarith

/-! The score vanishes at the anchor of the supporting frame, with
uniformly bounded derivative in the chordal metric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X F U Z : Set ℂ}
    {a u : ℝ} {f : Biarc.Frame}

def tip (a : ℝ) (X U : Set ℂ) (f : Biarc.Frame) :=
  (U \ closure X) ∩ f.disk (a^8)

theorem Patch.display (h : Patch M a u X Z F f) (ho : IsOpen U)
    (hu : u ∈ zone) (ha : 0 < a) (hs : a^8 ≤ a/10^30/1000000) (hb : a^8 ≤ 1) :
    Display f u (a/10^30) (12*a^8) F (tip a X U f) := by
  have hl : tip a X U f ⊆ f.disk (a/10^30/1000000) :=
    fun z hz => lt_of_lt_of_le (show ‖stereo z - f.base‖ < a^8 from hz.2) hs
  refine ⟨h.anchor,h.opened,h.room,(ho.sdiff isClosed_closure).inter (f.disk_open _),hl,?_⟩
  intro z hz
  have he : ‖stereo z - f.base‖ ≤ a^8 :=
    le_of_lt (show ‖stereo z - f.base‖ < a^8 from hz.2)
  have hf : z ∈ F := h.room (lt_of_lt_of_le
    (show ‖stereo z - f.base‖ < a/10^30/1000000 from hl hz) (by linarith only [ha]))
  refine ⟨?_,le_of_not_gt fun hg => hz.1.2 (subset_closure
    (show z ∈ X ∩ F from h.agrees.symm ▸ (show z ∈ arc f u ∩ F from ⟨hg,hf⟩)).1)⟩
  have ho' := (abs_le.mp (abs_real_inner_le_norm f.normal (stereo z - f.base))).2
  rw [inner_sub_right,f.nb,sub_zero,f.norm_normal,one_mul] at ho'
  have hd := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hd' : (a^8)^2 ≤ a^8 := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) hb
  have hκ : -11 ≤ u := hu.1
  rw [f.score_chord _ (stereo_unit _)]
  linarith only [ho',he,hd,hd',pow_nonneg ha.le 8,mul_le_mul_of_nonneg_right hκ
    (sq_nonneg ‖stereo z - f.base‖)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
