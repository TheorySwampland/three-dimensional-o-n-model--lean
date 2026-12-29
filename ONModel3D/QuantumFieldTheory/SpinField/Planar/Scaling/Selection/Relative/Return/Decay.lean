module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Confinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
import Mathlib.Tactic.Positivity

/-! A strict power gain for narrow layer intersections of the
ordinary critical bridge. The diameter estimate applies even if
an endpoint is at distance one from the layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics
open NonGaussian (betaChi twoPoint)
open Equator.Arm.Opening.Guard.Hole (box_add box_grow)
open scoped ENNReal

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem decay (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∃ κ > (0:ℝ), ∀ (x y : Site) (z : ℤ) (r s : ℕ),
      z < x 0 → y 0 ≤ z → 1 ≤ r → 1 ≤ s → (s:ℝ) ≤ ‖x-y‖ → ∀ ε > (0:ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ a b : ↥(box N), a.val = x → b.val = y →
        (mass z r a b).toReal ≤ C * ((r:ℝ)/s)^κ * twoPoint ν (y-x) + ε := by
  obtain ⟨P,_,hp⟩ := Equator.Window.Bridge.Protection.projection Current.bounded_twist
  obtain ⟨L,_,hl⟩ := Sheet.local_hit
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L*8) (by decide : (1:ℕ) < 2)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (max 64 (P*2^j)) (by decide : (1:ℕ) < 2)
  have hA := (le_max_left ..).trans hd.le
  have hP := (le_max_right ..).trans hd.le
  have hη : 0 < centerBudget (2^d) := by unfold centerBudget; positivity
  obtain ⟨k,K,hK,h⟩ := hl _ hη
  refine local_dyadic_decay hν hA hK (k := k) ?_
  filter_upwards [h] with i hi
  intro T
  filter_upwards [hi,eventually_ge_atTop (T + L*2^(i+k+3))] with N hN hn z c hc a b hab
  obtain ⟨hc,hz⟩ := mem_filter.mp hc
  have hu : L*2^(i+k+3) ≤ 10*2^(j+(i+k)) := by
    calc
      _ = L*8*2^(i+k) := by rw [pow_add _ _ 3]; ring
      _ ≤ 10*2^j * 2^(i+k) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [pow_add _ j (i+k),Nat.mul_assoc]
  have hv : P*2^(j+(i+k)) ≤ 2^d*2^(i+k) := by
    rw [pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hP
  refine confine hp hu hv (fun y hy => box_grow hn (box_add hc hy)) a b _ _ ?_
  intro q hq
  simpa only [hz] using hN q c hq a b hab

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
