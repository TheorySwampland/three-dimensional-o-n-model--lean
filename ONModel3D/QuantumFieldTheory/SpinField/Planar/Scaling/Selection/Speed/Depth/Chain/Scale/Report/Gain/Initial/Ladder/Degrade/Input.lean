module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Propagation
import Mathlib.Tactic.Positivity

/-! Two ways of starting the tower. The first uses letters
already drawn at the fine scale. The second creates a new letter
from a deterministic statistic of a fixed finite word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory
open Recovery.Letter
open Piece (Heights Vector rule)
open Quantize (Plan)
open UniqueCFT.Report (Law)
open scoped Classical

variable {q r n : ℕ} {Δ m δ M : ℝ} {H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (P : Plan H (volume : Measure (Heights q)))
    (u : Order q r) (hΔ : Δ < 3/4) (e : Tag.Gain)

def front : ∀ k, Word (Alphabet P r) (span 1 k) → Law (Alphabet P r) :=
  grow (parent P u hΔ e) (parent P u hΔ e)

def marked (m : ℝ) (f : Word Tag.Bits n → Vector q r) :
    ∀ k, Word Tag.Bits (span n k) → Law (Alphabet P r) :=
  grow (fun w => rule P r m (f w)) (parent P u hΔ e)

variable {P e}

theorem ideal (x : Vector q r) (hδ : 0 ≤ δ) (hx : 1 + ‖x‖ ≤ M) :
    Good P m δ M x (rule P r m x) := by
  have hM : 0 ≤ M := (add_nonneg zero_le_one (norm_nonneg _)).trans hx
  exact ⟨hx,by simpa only [sub_self,abs_zero,Finset.sum_const_zero] using mul_nonneg hδ hM⟩

theorem front_good (hm : 0 < m) (he : e.val ≤ δ) (hp : Accurate P r m δ)
    (hM : 1 ≤ M) (k : ℕ) (x : Word (Vector q r) (span 1 k)) (hx : ∀ d, 1 + ‖x d‖ ≤ M) :
    Good P m δ (100^k*(100*M)) (signal u Δ (join u Δ) k x)
      ((Law.array fun d => rule P r m (x d)).bind (front P u hΔ e k)) := by
  let K := parent P u hΔ e
  let F := rule P r m
  change Good _ _ _ _ _ (input F (grow K K k) x)
  rw [input_grow]
  refine grow_good u hΔ hm he hp (one_le_mul_of_one_le_of_one_le (by norm_num) hM)
    (join u Δ) (input F K) (fun z => 1 + ‖z‖ ≤ M) ?_ k x hx
  intro y hy
  exact next_good u hΔ hm he hp hM (x := y) (p := fun d => F (y d)) fun d =>
    ideal _ (e.pos.le.trans he) (hy d)

theorem marked_good (hm : 0 < m) (he : e.val ≤ δ) (hp : Accurate P r m δ)
    (hM : 1 ≤ M) (f : Word Tag.Bits n → Vector q r)
    (hf : ∀ w, 1 + ‖f w‖ ≤ M) (k : ℕ) (x : Word Tag.Bits (span n k)) :
    Good P m δ (100^k*M) (signal u Δ f k x) (marked P u hΔ e m f k x) :=
  grow_good u hΔ hm he hp hM f (fun w => rule P r m (f w))
    (fun _ => True) (fun w _ => ideal _ (e.pos.le.trans he) (hf w)) k x fun _ => trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
