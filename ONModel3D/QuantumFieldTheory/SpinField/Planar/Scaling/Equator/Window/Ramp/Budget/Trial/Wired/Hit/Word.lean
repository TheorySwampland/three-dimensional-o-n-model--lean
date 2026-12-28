module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Hold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Jump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Erase

/-! An avoiding word in the wired graph has at most its original
mass. Lifting the list of physical vertices accounts for every
word that avoids the contracted root, including both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open NonGaussian.Bridge Chain
open Current.Twist.Row.Removal.Erase (words)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (H : Finset V) {x : V}

def missed (x y : V) (w : List V) : ℝ≥0∞ :=
  if ∀ i ∈ w, i ∉ H then ordinary g 1 x y w else 0

theorem word (hx : x ∉ H) (y : V) (w : List V) :
    ordinary (wire g H) 1 (some x) (some y) (w.map some) ≤ missed g H x y w := by
  refine (ENNReal.mul_le_mul_iff_right (Z_pos (wire g H) 1).ne' (Z_top _ _)).mp ?_
  rw [← bare_vacuum, bare g H hx, missed]
  split
  · rename_i hw
    refine (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top _ _)).mp ?_
    rw [mul_left_comm (Z g 1) (Z (wire g H) 1), ← bare_vacuum,
      mul_left_comm (Z g 1), mul_left_comm (Z (wire g H) 1)]
    exact mul_le_mul_right (hold_ratio g H (q := 1) le_rfl hw) _
  rw [zero_mul, mul_zero]

theorem miss_le (hx : x ∉ H) (y : V) :
    (∑' w, missed (wire g H) {none} (some x) (some y) w) ≤ ∑' w, missed g H x y w := by
  have hi : Function.Injective (List.map (some : V → Option V)) :=
    List.map_injective_iff.mpr (Option.some_injective V)
  refine le_trans (le_of_eq (hi.tsum_eq (f := missed (wire g H) {none} (some x) (some y))
    ?_).symm) ?_
  · intro w hw
    refine words fun hn => hw ?_
    exact ite_eq_right fun h => h none hn (Finset.mem_singleton_self _)
  refine tsum_le_tsum fun w => ?_
  have hn : ∀ i ∈ w.map some, i ∉ ({none} : Finset (Option V)) := by simp
  rw [missed, ite_eq_left hn]
  exact word g H hx y w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
end
