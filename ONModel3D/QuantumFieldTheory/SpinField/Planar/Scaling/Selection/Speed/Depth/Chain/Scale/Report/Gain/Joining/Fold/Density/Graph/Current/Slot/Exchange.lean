module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Slot.Entry
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absolute summability before choosing the order of phase and shell. This allows a phase probe with growth up to the original time discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot

open Filter Finset MeasureTheory Network
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Touch.Halo (slot slot_pull)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5000

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ} {a b : P → ℝ}
    {Y : F.Quantity o P} {e : P → ℤ}

variable (h : Margin F δ)
    (hr : Timed F (Time.discount F δ) (stretch b) (Y.pull Prod.fst measurable_fst))
    (S : F.Quantity o (Q × ℕ)) (c : Weight Q)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) {f : P → Q}
    (hf : Measurable f) (hY : Y.weight = Weight.one)
    (T : F.Tables) (u : Wide) (p : P)

variable {g : ℤ → ℝ}

include h hf hY in
theorem summable (hg : Summable (fun n : ℤ => |g n| * (Time.discount F δ)^n.natAbs)) :
    Summable (fun v : ℤ × ℕ => g v.1 *
      (coefficient S c G hG T u (f p) v.2 * slot hr T u v.1 (p,v.2))) := by
  let x := readings hr S c G hG hf hY T
  let C := |b p| * ‖x‖ * |c.level u (f p)|
  have ht := h.unit.1
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  refine Summable.of_norm_bounded
    ((hg.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)).mul_right C) ?_
  rintro ⟨n,j⟩
  rw [entry hr S c G hG hf hY,Real.norm_eq_abs]
  simp only [abs_mul,abs_of_pos (pow_pos ht _),
    abs_of_pos (pow_pos (by norm_num : (0:ℝ) < 3/4) _)]
  have he := Table.norm_eval_le x (u,n,p,j)
  rw [Real.norm_eq_abs] at he
  dsimp only [C]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
      (by positivity)) (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
  ring

theorem exchange (hg : Summable (fun n : ℤ => |g n| * (Time.discount F δ)^n.natAbs)) :
    HasSum (fun j : ℕ => ∑' n : ℤ, g n *
      (coefficient S c G hG T u (f p) j * slot hr T u n (p,j)))
      (∑' n : ℤ, g n * slot (Shell.apply_tally h hr S c G hG hf hY) T u n p) := by
  have hs := summable h hr S c G hG hf hY T u p hg
  have h₁ := hs.hasSum.prod_fiberwise
    (g := fun n => g n * slot (Shell.apply_tally h hr S c G hG hf hY) T u n p)
    (fun n => (slot_apply_tally h hr S c G hG hf hY T u p n).mul_left _)
  rw [h₁.tsum_eq]
  exact (Equiv.prodComm ℕ ℤ).hasSum_iff.mpr hs.hasSum |>.prod_fiberwise
    (fun j => (hs.prod_symm.prod_factor j).hasSum)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot
end
