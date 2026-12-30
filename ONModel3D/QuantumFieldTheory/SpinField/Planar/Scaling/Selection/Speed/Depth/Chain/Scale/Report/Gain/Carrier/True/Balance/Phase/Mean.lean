module

public import ONModel3D.Definition
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! The mean over any full period is translation invariant. A double
average compares two periods without choosing representatives
compatibly across different resolutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset
open scoped Classical

abbrev Cell (n : ℕ) := Fin 3 → ZMod (n+1)

def residue (n : ℕ) (x : Site) : Cell n := fun k => x k

def lift {n : ℕ} (a : Cell n) : Site := fun k => (a k).val

theorem residue_lift {n : ℕ} (a : Cell n) : residue n (lift a) = a := by
  funext k
  simp only [residue,lift,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem residue_add (n : ℕ) (x y : Site) :
    residue n (x+y) = residue n x + residue n y := by
  funext k
  exact Int.cast_add _ _

def Reads (n : ℕ) (f : Site → ℝ) : Prop :=
  ∀ x y, residue n x = residue n y → f x = f y

def mean (n : ℕ) (f : Site → ℝ) : ℝ :=
  (∑ a : Cell n, f (lift a)) / Fintype.card (Cell n)

theorem mean_const (n : ℕ) (r : ℝ) : mean n (fun _ => r) = r := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem mean_add (n : ℕ) (f g : Site → ℝ) :
    mean n (fun x => f x + g x) = mean n f + mean n g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_mul (n : ℕ) (a : ℝ) (f : Site → ℝ) :
    mean n (fun x => a * f x) = a * mean n f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_nonneg (n : ℕ) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean n f :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)

theorem mean_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → Site → ℝ) :
    (∑ i ∈ s, mean n (f i)) = mean n (fun x => ∑ i ∈ s, f i x) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]

theorem mean_shift {n : ℕ} {f : Site → ℝ} (h : Reads n f) (z : Site) :
    mean n (fun x => f (x + z)) = mean n f := by
  unfold mean
  refine congrArg (· / (Fintype.card (Cell n) : ℝ)) ?_
  refine Fintype.sum_equiv (Equiv.addRight (residue n z)) _ _ (fun a => h _ _ ?_)
  rw [residue_add, residue_lift, residue_lift]
  rfl

theorem mean_comm (n m : ℕ) (f : Site → Site → ℝ) :
    mean n (fun x => mean m (f x)) = mean m (fun y => mean n (fun x => f x y)) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]
  ring

theorem agree {n m : ℕ} {f : Site → ℝ} (hn : Reads n f) (hm : Reads m f) :
    mean n f = mean m f := by
  have hy (y : Site) : mean m (fun x => f (y+x)) = mean m f := by
    simpa only [add_comm y] using mean_shift hm y
  have h := mean_comm m n (fun x y => f (y+x))
  simpa only [mean_shift hn,hy,mean_const] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase
end
