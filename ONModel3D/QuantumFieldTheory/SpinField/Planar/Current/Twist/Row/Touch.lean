module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Green

/-! First entrance for the transverse line. The recursion stops before
integrating the holding interval at the entrance vertex. A hit includes
the complete mass of the continuation from the remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
    {A : Finset V} {x : V} {q : V → ℝ}

/-- Count entrances within the first `n` inspected sites. -/
def touch (A : Finset V) : ℕ → V → Reading V
  | 0 => 0
  | n + 1 => fun x => if x ∈ A then R.sourceMap x else step R.base (touch A n) x

theorem touch_in (n : ℕ) (hx : x ∈ A) (q : V → ℝ) :
    touch R A (n+1) x q = R.M x q := by
  simp only [touch, hx, ite_true]
  rfl

theorem touch_out (n : ℕ) (hx : x ∉ A) :
    touch R A (n+1) x = step R.base (touch R A n) x := by
  simp only [touch, hx, ite_false]

theorem touch_nonneg (A : Finset V) (n : ℕ) (x : V) (hq : 0 ≤ q) :
    0 ≤ touch R A n x q := by
  induction n generalizing x q with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hx : x ∈ A
    · rw [touch_in R n hx]; exact R.M_nonneg x q
    rw [touch_out R n hx, step_eval]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (R.base.jump_nonneg _ _)
      (hold_nonneg _ _ hq fun r hr _ => ih y hr)

theorem step_source_le (x : V) (hq : 0 ≤ q) :
    step R.base R.sourceMap x q ≤ R.M x q := by
  rw [R.single_step hq]
  exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (R.field x) zero_le_two)
    (hold_nonneg _ _ hq fun _ _ _ => (R.Z_pos _).le))

theorem touch_le (A : Finset V) (n : ℕ) (x : V) (hq : 0 ≤ q) :
    touch R A n x q ≤ R.M x q := by
  induction n generalizing x q with
  | zero => exact R.M_nonneg x q
  | succ n ih =>
    by_cases hx : x ∈ A
    · exact (touch_in R n hx q).le
    rw [touch_out R n hx]
    exact (step_mono R.base hq (G := R.sourceMap) (fun y _ hr _ => ih y hr) x).trans
      (step_source_le R x hq)

theorem step_touch_le (A : Finset V) (n : ℕ) (x : V) (hq : 0 ≤ q) :
    step R.base (touch R A n) x q ≤ touch R A (n+1) x q := by
  by_cases hx : x ∈ A
  · rw [touch_in R n hx]
    exact (step_mono R.base hq (G := R.sourceMap)
      (fun y _ hr _ => touch_le R A n y hr) x).trans (step_source_le R x hq)
  exact (congrArg (fun F : Reading V => F q) (touch_out R n hx)).ge

/-- Unnormalized mass of all finite first entrances. -/
def hit (A : Finset V) (x : V) : ℝ := ⨆ n, touch R A n x 1

theorem hit_le (A : Finset V) (x : V) : hit R A x ≤ R.M x 1 :=
  ciSup_le fun n => touch_le R A n x zero_le_one

theorem touch_le_hit (A : Finset V) (n : ℕ) (x : V) :
    touch R A n x 1 ≤ hit R A x :=
  le_ciSup (show BddAbove (Set.range fun k => touch R A k x 1) from
    ⟨R.M x 1, Set.forall_mem_range.mpr fun k => touch_le R A k x zero_le_one⟩) n

theorem hit_nonneg (A : Finset V) (x : V) : 0 ≤ hit R A x :=
  (touch_nonneg R A 0 x zero_le_one).trans (touch_le_hit R A 0 x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
