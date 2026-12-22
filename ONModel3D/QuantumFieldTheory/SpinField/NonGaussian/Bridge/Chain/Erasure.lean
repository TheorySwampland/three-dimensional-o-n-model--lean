module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Reading

/-! The lost ordinary and single-marked probe masses equal the same exterior row decrement, integrated against the original inner chain. The second identity keeps the true holding time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

theorem erase_mag (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) (D : Finset I) :
    outer g q a D (fun r => mag g q D - mag g r D) =
      innerSum g q D (drop g q a D) := by
  have he (i j : I) : response g q i j = see g q i j (fun _ => 1) := by
    rw [see_const g hq,mul_one]
  simpa only [mass,mag,row,one_mul] using swap_reading g hq a D (T := response g)
    (f := fun _ => 1) continuous_const (fun _ _ => continuous_response ..) he
    (fun b i j => by simp only [one_mul]; exact switch g hq hQ a b i j)

theorem read_elapsed (hq : 0 ≤ q) (a b : I) (Y : Finset I) :
    (∑ x ∈ Y, pairResponse g q a b x / 2) = see g q a b (elapsed q Y) := by
  unfold elapsed
  rw [see_sum g hq a b Y (f := fun x r => q x - r x)
    (fun _ => continuous_const.sub (continuous_apply _))]
  exact Finset.sum_congr rfl fun x _ => (time_law g hq a b x).symm

theorem erase_probe (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) (D Y : Finset I) :
    outer g q a D (fun r => probe g q D Y - probe g r D Y) =
      innerSum g q D (fun r => elapsed q Y r * drop g q a D r) := by
  let T (r : I → ℝ) (i j : I) := ∑ x ∈ Y, pairResponse g r i j x / 2
  refine swap_reading g hq a D (T := T) (continuous_elapsed q Y)
    (fun _ _ => continuous_finsetSum _ fun _ _ => (continuous_pairResponse ..).div_const _)
    (fun i j => read_elapsed g hq i j Y) ?_
  intro b i j
  simp only [T,elapsed,Finset.sum_mul]
  rw [see_sum g hq a b Y (f := fun x r => pairResponse g r i j x / 2)
    (fun _ => (continuous_pairResponse ..).div_const _),
    see_sum g hq i j Y (f := fun x r => (q x - r x)*response g r a b)
      (fun _ => (continuous_const.sub (continuous_apply _)).mul (continuous_response ..))]
  exact Finset.sum_congr rfl fun x _ => switch_time g hq hQ a b i j x

omit [Fintype I] [DecidableEq I] in
theorem elapsed_nonneg (h : (r : I → ℝ) ≤ q) (Y : Finset I) :
    0 ≤ elapsed q Y r := Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (h _)

omit [Fintype I] [DecidableEq I] in
theorem elapsed_eq {Y : Finset I} (hc : ∀ x ∈ Y, q x = 1) (r : I → ℝ) :
    elapsed q Y r = Marked.stay Y r :=
  Finset.sum_congr rfl fun x hx => by rw [hc x hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
