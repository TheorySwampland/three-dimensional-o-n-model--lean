module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row

/-! Sum the small-window response averages before bounding any row.
Every fixed offset sends the small-window centers injectively into
the common large window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Arrival Critical Linear NonGaussian.Bridge StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {N r t L : ℕ} {z u : Site}

theorem room (hL : 4 ≤ L) (hr : 4*r ≤ t) (hu : u ∈ box (2*t+r)) :
    ‖u‖ + (↑(L*r : ℕ) : ℝ) ≤ (↑(L*t : ℕ) : ℝ) := by
  refine (add_le_add (mem_box_norm.mp hu) le_rfl).trans ?_
  have h := Nat.mul_le_mul_left L hr
  rw [mul_left_comm L 4] at h
  have h' := Nat.mul_le_mul_right t hL
  exact_mod_cast (show 2*t+r+L*r ≤ L*t by omega)

theorem inner (hr : 4*r ≤ t) (hu : u ∈ box (2*t+r)) :
    ‖u‖ + (↑(3*r : ℕ) : ℝ) ≤ (↑(3*t : ℕ) : ℝ) := by
  refine (add_le_add (mem_box_norm.mp hu) le_rfl).trans ?_
  exact_mod_cast (show 2*t+r+3*r ≤ 3*t by omega)

theorem sum_mean (hb : 0 ≤ β) (q : ↥(box N) → ℝ) (a : ↥(box N)) (z : Site)
    (hr : 4*r ≤ t) :
    (∑ u ∈ box (2*t+r), Linear.mean hb q a (z+u) (3*r)) ≤
      ((box (3*t)).card:ℝ) * Linear.mean hb q a z (3*t) := by
  let G := freeGraph hb (box N)
  let F (x : Site) := response G q a (place N z x)
  have hs (v : Site) (hv : v ∈ box (3*r)) :
      (∑ u ∈ box (2*t+r), response G q a (place N (z+u) v)) ≤ ∑ x ∈ box (3*t), F x := by
    refine Finset.sum_le_sum_of_injOn (fun u => u+v)
      (fun _ _ _ _ h => add_right_cancel h) ?_ (fun u _ => ?_) (fun _ _ _ => response_nonneg ..)
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact mem_box_norm.mpr ((norm_add_le _ _).trans
        ((add_le_add le_rfl (mem_box_norm.mp hv)).trans (inner hr hu)))
    · simp only [F,place,add_assoc,le_refl]
  have hcard (n : ℕ) : 0 < ((box n).card:ℝ) := by rw [Pressure.box_card]; positivity
  unfold Linear.mean
  rw [← Finset.sum_div,Finset.sum_comm]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hs) (hcard _).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold F G
  have h₁ := hcard (3*r)
  have h₂ := hcard (3*t)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
