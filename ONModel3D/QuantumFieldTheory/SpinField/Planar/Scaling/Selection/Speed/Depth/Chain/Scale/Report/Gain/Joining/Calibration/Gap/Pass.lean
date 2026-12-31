module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Cell

/-! Each pass through the ordered children adds a reading on the
original word. Earlier readings are never evaluated on a corrected
word. The test at each pass includes every remaining unmerged factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset
open Recovery.Letter (Word)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ}

structure Pass (A E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m r : ℕ) where
  advance : E →L[ℝ] E
  edit : Word A m → E →L[ℝ] ℝ
  inner : ∀ w v, (∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i) → edit w = edit v

namespace Pass

def join (L : E →L[ℝ] E) : Pass A E m r where
  advance := L
  edit _ := 0
  inner _ _ _ := rfl

variable (s : ℕ → Pass A E m r)

def run : ℕ → E →L[ℝ] E
  | 0 => 1
  | n+1 => (s n).advance.comp (run n)

def change (n : ℕ) (w : Word A m) : E →L[ℝ] ℝ :=
  ∑ j ∈ range n, ((s j).edit w).comp (run s j)

omit [Fintype A] in
theorem agree (n : ℕ) (w v : Word A m)
    (h : ∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i) :
    change s n w = change s n v := by
  exact sum_congr rfl fun j _ => by rw [(s j).inner w v h]

def Exact (P : Pass A E m r) (U : Word A m → ℝ) (O O' : E →L[ℝ] ℝ) :=
  ∀ x, O x + ∑ w, U w * P.edit w x = O' (P.advance x)

theorem identity (U : Word A m → ℝ) (O : ℕ → E →L[ℝ] ℝ)
    (n : ℕ) (h : ∀ j < n, (s j).Exact U (O j) (O (j+1))) (x : E) :
    O 0 x + ∑ w, U w * change s n w x = O n (run s n x) := by
  induction n with
  | zero =>
    simp only [change,range_zero,sum_empty,_root_.zero_apply,mul_zero,sum_const_zero,
      add_zero,run]
    rfl
  | succ n ih =>
    have hs (w : Word A m) : change s (n+1) w =
        change s n w + ((s n).edit w).comp (run s n) := sum_range_succ _ n
    simp only [hs,_root_.add_apply,ContinuousLinearMap.comp_apply,mul_add,sum_add_distrib]
    rw [← add_assoc,ih (fun j hj => h j (by omega))]
    exact h n (by omega) _

omit [Fintype A] in
theorem telescope (b W : ℕ → ℝ) (n : ℕ) (hb : ∀ j < n, 0 ≤ b j)
    (h : ∀ j < n, ∀ x, W (j+1) * ‖(s j).advance x‖ ≤ b j * (W j * ‖x‖)) (x : E) :
    W n * ‖run s n x‖ ≤ (∏ j ∈ range n, b j) * (W 0 * ‖x‖) := by
  induction n with
  | zero => rw [range_zero,prod_empty,one_mul,run]; exact le_rfl
  | succ n ih =>
    rw [run,ContinuousLinearMap.comp_apply,prod_range_succ,mul_comm _ (b n),mul_assoc]
    exact (h n (by omega) _).trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => hb j (by omega)) (fun j hj => h j (by omega))) (hb n (by omega)))

end Pass
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
