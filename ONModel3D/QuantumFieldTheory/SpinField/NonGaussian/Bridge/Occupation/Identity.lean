module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Measure

/-! The finite marked identity of xy-threshold/dormant/residence.md (4).
A common path runs from a to b for all the marked observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [DecidableEq I]

private theorem close_one (T : Table I) (a b : I) :
    close a T (unit b) 0 = if a = b then T 0 0 else 0 := by
  have hz : (unit b : I → ℕ) - unit b = 0 := funext fun _ => Nat.sub_self _
  by_cases he : a = b
  · subst a
    rw [close,hz]
    simp [unit]
  · simp [close,unit,he]

variable [Fintype I] [Fintype E] (g : Graph I E)

/-- The initial moment contains both signs of the distinguished leg.
At unit radii a mark is a pure second harmonic. -/
def moment (a b : I) (w : List I) : ℝ :=
  active a (marked g w) (unit b) 0 1

theorem identity_at {r : I → ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (a b : I) (w : List I) :
    (∫⁻ h, ENNReal.ofReal (marked g w 0 0 (h 0)) ∂Walk.paths g a b (initial r)) =
      ENNReal.ofReal (active a (marked g w) (unit b) 0 r) := by
  let T := marked g w
  rw [Walk.paths_stop g a b (initial r) (f := T 0 0) (T 0 0).continuous]
  refine Walk.integral_eq g (Q := 1) (F := fun i q => active i T (unit b) 0 q)
    (Walk.stop_continuous b (T 0 0).continuous) (fun i => (active i T (unit b) 0).continuous)
    ?_ ?_ ?_ a (initial r) hr hu
  · intro i q hq hu
    rw [Walk.stop]
    split
    · exact marked_nonneg g hq hu w _ _
    · exact le_rfl
  · intro i q hq hu
    exact add_nonneg (marked_nonneg g hq hu w _ _) (marked_nonneg g hq hu w _ _)
  · intro i q hq _
    rw [show active i T (unit b) 0 q = _ from marked_equation g w i (unit b) 0 q hq,
      close_one]
    refine congrArg (· + _) ?_
    by_cases he : i = b
    · rw [ite_eq_left he]
      simp only [Walk.stop,ite_eq_left he]
      rfl
    · simp [he,Walk.stop]

theorem identity (a b : I) (w : List I) :
    (∫⁻ h, ENNReal.ofReal (marked g w 0 0 (h 0)) ∂Walk.paths g a b (initial 1)) =
      ENNReal.ofReal (moment g a b w) :=
  identity_at g zero_le_one le_rfl a b w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
