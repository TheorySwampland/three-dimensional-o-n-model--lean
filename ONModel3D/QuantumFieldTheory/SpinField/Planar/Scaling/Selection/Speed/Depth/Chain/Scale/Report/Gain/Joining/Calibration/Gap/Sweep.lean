module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Identity

/-! One active set, mode assignment and distinguished child produce
one sweep. The empty contribution is assigned to inactive children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Active Mode)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {t : ℝ}

structure Sweep (A E : Type) [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m r : ℕ) where
  length : ℕ
  start : (A → E) →L[ℝ] E
  pass : ℕ → Pass A E m r

namespace Sweep

variable (s : Sweep A E m r)

def edit (w : Word A m) : (A → E) →L[ℝ] ℝ :=
  (Pass.change s.pass s.length w).comp s.start

def output : (A → E) →L[ℝ] E :=
  (Pass.run s.pass s.length).comp s.start

theorem inner (w v : Word A m) (h : ∀ i : Grid m, i.val ∈ box (m-r) → w i = v i) :
    s.edit w = s.edit v := by
  rw [edit,edit,Pass.agree s.pass s.length w v h]

theorem identity (U : Word A m → ℝ) (O : ℕ → E →L[ℝ] ℝ)
    (h : ∀ j < s.length, (s.pass j).Exact U (O j) (O (j+1))) (x : A → E) :
    O 0 (s.start x) + ∑ w, U w * s.edit w x = O s.length (s.output x) :=
  Pass.identity s.pass U O _ h _

theorem bound (b W : ℕ → ℝ) {z : ℝ} (hW : 0 < W s.length)
    (hb : ∀ j < s.length, 0 ≤ b j)
    (h : ∀ j < s.length, ∀ x, W (j+1) * ‖(s.pass j).advance x‖ ≤ b j * (W j * ‖x‖))
    (x : A → E) (hz : W 0 * ‖s.start x‖ ≤ z) :
    ‖s.output x‖ ≤ ((∏ j ∈ range s.length, b j) * z) / W s.length := by
  rw [le_div_iff₀ hW,mul_comm]
  exact (Pass.telescope s.pass b W _ hb h _).trans (mul_le_mul_of_nonneg_left hz
    (prod_nonneg fun j hj => hb j (mem_range.mp hj)))

end Sweep

structure Bundle (A E : Type) [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m r : ℕ) (t : ℝ) where
  sweep : ∀ s : Active m t, (Fin s.val.card → Mode A) → Grid m → Sweep A E m r
  silent : ∀ s j i, i ∉ s.val → (sweep s j i).start = 0

namespace Bundle

variable (b : Bundle A E m r t) (s : Active m t) (j : Fin s.val.card → Mode A)
    {i : Grid m} (hi : i ∉ s.val)

include hi

theorem silent_edit (w : Word A m) : (b.sweep s j i).edit w = 0 := by
  rw [Sweep.edit,b.silent s j i hi,ContinuousLinearMap.comp_zero]

theorem silent_output : (b.sweep s j i).output = 0 := by
  rw [Sweep.output,b.silent s j i hi,ContinuousLinearMap.comp_zero]

end Bundle
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
