module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Balance

/-! A single weighted sum of the endpoint, local circulation and
boundary errors controls both experimental tests on a finite grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical Difference Source
open Collision (State)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

namespace Difference

variable (B : Finset Site) (F : Fin 3 → Site → ℝ) (j : Fin 3) (R : ℕ)
    (a : Spacing) (m : Motion)

def charge (i : Fin 3) (x : Site) : ℝ :=
  |F i (endPoint j R x)| + (∑ r ∈ Finset.range R,
    |pair (frame i j (middle j r x)) F (loop i j (middle j r x))|) + |boundary B F j R i x|

def budget : ℝ :=
  (∑ x ∈ thicken B, ∑ i,
    (|sampled a m.shear i x| + |sampled a m.axial i x|) * charge B F j R i x) / (2 * a.val)

theorem loss_le (i : Fin 3) (x : Site) : |loss B F j R i x| ≤ charge B F j R i x :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))) le_rfl)

theorem bound (v : Fin 3 → Site → ℝ)
    (hv : ∀ i x, |v i x| ≤ |sampled a m.shear i x| + |sampled a m.axial i x|) :
    |pair (thicken B) (loss B F j R) v| / (2 * a.val) ≤ budget B F j R a m := by
  refine div_le_div_of_nonneg_right ?_ (mul_pos two_pos a.property).le
  unfold pair
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [abs_mul]
  exact mul_le_mul (hv i x) (loss_le B F j R i x) (abs_nonneg _) (by positivity)

def moment : ℝ :=
  ∑ x ∈ B, m.weight (latticePoint a.val x) * scalar F j R x

end Difference

namespace Source

variable (ν : State) (z : Spacing → Spacing) (a : Spacing)
    (w : Word) (T : Sensor) (c : ℝ) (j : Fin 3) (R : ℕ) {S : LatticeFamily}

theorem drift_bound (hS : IsRawField S) (ht : Encloses a w T) :
    |w.drift (law ν S z a) (T.diagonal ν S z a w)| ≤
      budget T.sites (balance ν S z a w T c) j R a w.move := by
  have h := Difference.bound T.sites (balance ν S z a w T c) j R a w.move
    (sampled a w.move.shear) (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))
  have ha : 0 < 2 * a.val := mul_pos two_pos a.property
  rw [← Difference.shear, shear ν z a w T c hS ht, abs_mul, abs_of_pos ha,
    mul_div_cancel_left₀ _ ha.ne'] at h
  exact h

theorem trace_bound (hS : IsRawField S) (ht : Encloses a w T) :
    |w.remainder (law ν S z a) (T.diagonal ν S z a w) c -
        moment T.sites (balance ν S z a w T c) j R a w.move| ≤
      budget T.sites (balance ν S z a w T c) j R a w.move := by
  let F := balance ν S z a w T c
  have h := Difference.bound T.sites F j R a w.move (sampled a w.move.axial)
    (fun _ _ => le_add_of_nonneg_left (abs_nonneg _))
  have ha : 0 < 2 * a.val := mul_pos two_pos a.property
  have e : pair (thicken T.sites) (loss T.sites F j R) (sampled a w.move.axial) =
      2 * a.val * (w.remainder (law ν S z a) (T.diagonal ν S z a w) c -
        moment T.sites F j R a w.move) := by
    rw [mul_sub, eq_sub_iff_add_eq, ← axial ν z a w T c hS ht]
    exact (Difference.axial T.sites F j R a w.move).symm
  rw [e, abs_mul, abs_of_pos ha, mul_div_cancel_left₀ _ ha.ne'] at h
  exact h

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
