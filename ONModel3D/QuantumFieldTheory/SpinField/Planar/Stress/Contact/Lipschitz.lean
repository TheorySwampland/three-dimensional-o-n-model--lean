module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg
import Mathlib.Analysis.Calculus.MeanValue

/-! A common first-order bound for all magnetic tests in one word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

theorem test_lipschitz {n : ℕ} (f : Fin n → SpinTest 2) :
    ∃ C : ℝ, 0 < C ∧ (∀ i x l, |f i x l| ≤ C) ∧
      (∀ i x y l, |f i x l - f i y l| ≤ C * ‖x - y‖) := by
  let h (i : Fin n) := max (SchwartzMap.seminorm ℝ 0 0 (f i))
    (SchwartzMap.seminorm ℝ 0 1 (f i))
  obtain ⟨D, hD⟩ := (Set.finite_range h).bddAbove
  let C := max 1 D
  have hh (i : Fin n) : h i ≤ C := (hD (Set.mem_range_self i)).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro i x l
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (f i x) l).trans ((SchwartzMap.norm_le_seminorm ℝ
      (f i) x).trans ((le_max_left _ _).trans (hh i)))
  · intro i x y l
    have hd (v : Point 2) : ‖fderiv ℝ (f i) v‖ ≤ C := by
      have hi := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (f i) 1 v
      rw [norm_iteratedFDeriv_one] at hi
      exact hi.trans ((le_max_right _ _).trans (hh i))
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (f i x - f i y) l).trans <|
      (convex_univ : Convex ℝ (Set.univ : Set (Point 2))).norm_image_sub_le_of_norm_fderiv_le
        (fun _ _ => (f i).differentiableAt) (fun v _ => hd v)
        (Set.mem_univ y) (Set.mem_univ x)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
