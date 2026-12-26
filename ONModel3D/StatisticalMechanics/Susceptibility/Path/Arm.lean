module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Extension

/-! Open paths after one or two cuts. A pair of transverse insertions
must connect together. The axial pair can also end on two field legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight
open Stiffness.Spectator (unit unit_cast)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

/-- A segment terminating on one field leg. -/
def arm (x : V) : Weight (V → ℕ) :=
  ∑ y, segment A x y * scalar (ENNReal.ofReal (f y))

theorem one_arm (x : V) :
    paired A f (unit (0,x)) = arm A f x * paired A f 0 := by
  have h := expansion A f 0 0 x
  simp only [zero_add, Pi.zero_apply, Nat.cast_zero, map_zero, zero_mul, fieldRate, ite_true] at h
  rw [h, arm, Finset.sum_mul]
  simp only [mul_assoc]

theorem join_free (p : Degree V) {c : Fin 3} (hc : c ≠ 0)
    (hp : ∀ z, p (c,z) = 0) (x y : V) :
    paired A f (p + unit (c,x) + unit (c,y)) = segment A x y * paired A f p := by
  rw [expansion, Finset.sum_eq_single x]
  · simp [fieldRate, hc, hp, unit, segment_symm A y x]
  · intro z _ hz
    simp [fieldRate, hc, hp, unit, hz]
  · simp

theorem join_active (a b : V) :
    paired A f (unit (0,a) + unit (0,b)) =
      segment A a b * paired A f 0 + arm A f a * arm A f b * paired A f 0 := by
  rw [expansion]
  simp only [mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_eq_single a]
    · simp [unit_cast, segment_symm A b a]
    · intro z _ hz
      simp [unit_cast, Ne.symm hz]
    · simp
  · rw [one_arm, mul_comm (arm A f a) (arm A f b), mul_assoc]
    simp only [fieldRate, ite_true, arm, Finset.sum_mul, mul_assoc]

theorem join_transverse (a b : V) :
    paired A f (unit (2,a) + unit (2,b)) = segment A a b * paired A f 0 := by
  simpa using join_free A f 0 (show (2 : Fin 3) ≠ 0 by decide) (fun _ => rfl) a b

theorem paired_difference (a b : V) :
    paired A f (unit (0,a) + unit (0,b)) =
      paired A f (unit (2,a) + unit (2,b)) + arm A f a * arm A f b * paired A f 0 := by
  rw [join_active, join_transverse]

theorem paired_mixed (a b x y : V) :
    paired A f (unit (0,a) + unit (0,b) + unit (1,x) + unit (1,y)) =
      paired A f (unit (2,a) + unit (2,b) + unit (1,x) + unit (1,y)) +
        arm A f a * arm A f b * segment A x y * paired A f 0 := by
  have hc : (1 : Fin 3) ≠ 0 := by decide
  have hd : (1 : Fin 3) ≠ 2 := by decide
  rw [join_free A f _ hc (fun _ => by simp [unit, hc]),
    join_free A f _ hc (fun _ => by simp [unit, hd]), paired_difference]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
