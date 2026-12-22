module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Result

/-! The two-leg visit bound of `switch/identity.md` (4), before summing
the numbered bond lists. Follow the first positive leg until the
marked site is reached and reverse the other leg there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type}

namespace Orientation

variable [DecidableEq I]

theorem depart_zero (a : I) (l : List (I × I)) : depart a l (fun _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    simp only [depart,mul_zero,zero_add,ih]

theorem depart_mono {f g : I → List (I × I) → ℝ} (a : I) (l : List (I × I))
    (hf : ∀ x w, w.length < l.length → f x w ≤ g x w) :
    depart a l f ≤ depart a l g := by
  have h := depart_le (f := f) (g := g) (h := fun _ _ => 0) a l
    (fun x w hw => by simpa only [add_zero] using hf x w hw)
  rwa [depart_zero,add_zero] at h

end Orientation

open Bridge.Orientation

/-- Each two-leg orientation requiring a visit to `x` can be charged
to an orientation from `a` to `b`, even when the ends coincide. -/
theorem orient_visit_le [Fintype I] (l : List (I × I)) (a b x : I) :
    orient l (evaluation a * evaluation b / evaluation x ^ 2) ≤
      orient l (evaluation a / evaluation b) := by
  classical
  rw [sq,← mul_div_mul_right_eq_div (evaluation a) (evaluation b) (evaluation x)]
  change orient l (four a b x x) ≤ orient l (four a x b x)
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction generalizing a with
  | h l ih =>
    by_cases ha : x = a
    · subst a
      have he : four x b x x = (four x x b x)⁻¹ := by
        rw [four,four,inv_div,mul_comm (evaluation b)]
      rw [he,orient_inv]
    have h0 : leg a x = 0 := ite_eq_right ha
    have hm := depart_mono (f := fun y w => orient w (four y b x x))
      (g := fun y w => orient w (four y x b x)) a l (fun y w hw => ih w hw y)
    rw [← four_depart,← four_depart,h0,Int.cast_zero] at hm
    have hp : 0 < degree a l + (1 + (leg a b : ℝ) - 0 - 0) := by
      linarith only [leg_nonneg a b,degree_nonneg a l]
    apply le_of_mul_le_mul_left _ hp
    exact hm.trans (mul_le_mul_of_nonneg_right (by linarith only [leg_nonneg a b])
      (orient_nonneg l _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
