module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Visit

/-! Wiring increases the total dipole response and decreases the
contribution of avoiding words. The actual hitting mass therefore
increases, including when the two endpoints are distinct. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open NonGaussian.Bridge Thermal.Length
open Thermal.Ring.Patch (oneRoot)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (H : Finset V) {x y : V}

theorem visit_add (x y : V) :
    Arrival.visit g 1 x y (· ∈ H) + (∑' w, missed g H x y w) =
      ENNReal.ofReal (response g 1 x y) := by
  rw [Arrival.visit, tested, ← tsum_add, ← ordinary_total _ zero_le_one]
  refine tsum_congr fun w => ?_
  by_cases hw : ∀ i ∈ w, i ∉ H
  · have hn : ¬ ∃ i ∈ w, i ∈ H := by
      rintro ⟨i, hi, hm⟩
      exact hw i hi hm
    rw [Arrival.mark, ite_eq_right hn, missed, ite_eq_left hw, zero_mul, zero_add]
  have hn : ∃ i ∈ w, i ∈ H := by
    by_contra hn
    exact hw fun i hi hm => hn ⟨i, hi, hm⟩
  rw [Arrival.mark, ite_eq_left hn, missed, ite_eq_right hw, one_mul, add_zero]

theorem visit_wire (hx : x ∉ H) (hy : y ∉ H) :
    Arrival.visit g 1 x y (· ∈ H) ≤
      Arrival.visit (wire g H) 1 (some x) (some y) (· ∈ ({none} : Finset (Option V))) := by
  have he := visit_add (wire g H) {none} (some x) (some y)
  have hf := (ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he.le)).2
  apply ENNReal.le_of_add_le_add_right hf
  refine (add_le_add le_rfl (miss_le g H hx y)).trans ?_
  rw [visit_add, he]
  apply ENNReal.ofReal_le_ofReal
  have hr := Pair.response_le g H x y
  rwa [show oneRoot H x = some x from ite_eq_right hx,
    show oneRoot H y = some y from ite_eq_right hy] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
