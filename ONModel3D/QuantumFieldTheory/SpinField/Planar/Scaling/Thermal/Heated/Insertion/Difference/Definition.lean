module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Mirror

/-! Repeated unit differences of a local observable in the three axis
directions. The differences commute with each other and with translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {X Y : Observable} {r : ℕ} {B : ℝ}

/-- The translate of an observable. -/
def move (a : Site) (X : Observable) : Observable := fun σ => X (moveSpin a σ)

/-- The unit difference in the direction i. -/
def step (i : Fin 3) (X : Observable) : Observable := move (Pi.single i 1) X - X

theorem move_move (a b : Site) (X : Observable) : move a (move b X) = move (a+b) X := by
  funext σ
  change X (moveSpin b (moveSpin a σ)) = X (moveSpin (a+b) σ)
  congr 1
  funext x
  change σ (a + (b + x)) = σ (a + b + x)
  rw [add_assoc]

theorem move_zero (X : Observable) : move 0 X = X := by
  funext σ
  change X (moveSpin 0 σ) = X σ
  congr 1
  funext x
  change σ (0 + x) = σ x
  rw [zero_add]

theorem move_step (a : Site) (i : Fin 3) (X : Observable) : move a (step i X) = step i (move a X) := by
  have h : move a (move (Pi.single i 1) X) = move (Pi.single i 1) (move a X) := by
    rw [move_move,move_move,add_comm]
  exact congrArg (· - move a X) h

theorem step_comm (i j : Fin 3) : Function.Commute (step i) (step j) := by
  intro X
  change move _ (step j X) - step j X = move _ (step i X) - step i X
  rw [move_step,move_step]
  change (move _ (move _ X) - move _ X) - (move _ X - X) =
    (move _ (move _ X) - move _ X) - (move _ X - X)
  rw [move_move,move_move,add_comm (Pi.single j 1)]
  abel

theorem move_continuous (hX : Continuous X) (a : Site) : Continuous (move a X) :=
  hX.comp (continuous_shift a)

theorem step_continuous (hX : Continuous X) (i : Fin 3) : Continuous (step i X) :=
  (move_continuous hX _).sub hX

theorem step_depends (hX : DependsOn X (box r : Set Site)) (i : Fin 3) :
    DependsOn (step i X) (box (r+1) : Set Site) := by
  intro σ τ he
  have h₁ : X (moveSpin (Pi.single i 1) σ) = X (moveSpin (Pi.single i 1) τ) := by
    apply hX
    intro x hx
    refine he _ (mem_box_norm.mpr ((norm_add_le _ _).trans ?_))
    have hs : ‖(Pi.single i 1 : Site)‖ = 1 := by simp [Pi.norm_single]
    rw [hs,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_left (mem_box_norm.mp hx) 1
  exact congrArg₂ (· - ·) h₁ (hX fun x hx => he x (Critical.Cut.box_subset (Nat.le_succ r) hx))

theorem step_bound (hX : ∀ σ, |X σ| ≤ B) (i : Fin 3) (σ : SpinConfiguration 2) :
    |step i X σ| ≤ 2 * B :=
  (abs_sub _ _).trans ((add_le_add (hX _) (hX σ)).trans_eq (two_mul B).symm)

variable {i : Fin 3} {n : ℕ}

theorem iterate_continuous (hX : Continuous X) (i : Fin 3) (n : ℕ) : Continuous ((step i)^[n] X) := by
  induction n with
  | zero => exact hX
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_continuous ih i

theorem iterate_depends (hX : DependsOn X (box r : Set Site)) (i : Fin 3) (n : ℕ) :
    DependsOn ((step i)^[n] X) (box (r+n) : Set Site) := by
  induction n with
  | zero => exact hX
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_depends ih i

theorem iterate_bound (hX : ∀ σ, |X σ| ≤ B) (i : Fin 3) (n : ℕ) (σ : SpinConfiguration 2) :
    |(step i)^[n] X σ| ≤ 2^n * B := by
  induction n generalizing σ with
  | zero => simpa using hX σ
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact step_bound ih i σ

theorem move_iterate (a : Site) (i : Fin 3) (n : ℕ) (X : Observable) :
    move a ((step i)^[n] X) = (step i)^[n] (move a X) :=
  Function.Commute.iterate_right (f := move a) (g := step i) (fun X => move_step a i X) n X

/-- The difference with a multi-index. -/
def several (α : Fin 3 → ℕ) (X : Observable) : Observable :=
  (step 0)^[α 0] ((step 1)^[α 1] ((step 2)^[α 2] X))

/-- The order of a multi-index. -/
def order (α : Fin 3 → ℕ) : ℕ := α 0 + α 1 + α 2

theorem several_continuous (hX : Continuous X) (α : Fin 3 → ℕ) : Continuous (several α X) :=
  iterate_continuous (iterate_continuous (iterate_continuous hX _ _) _ _) _ _

theorem several_depends (hX : DependsOn X (box r : Set Site)) (α : Fin 3 → ℕ) :
    DependsOn (several α X) (box (r + order α) : Set Site) := by
  have h := iterate_depends (iterate_depends (iterate_depends hX 2 (α 2)) 1 (α 1)) 0 (α 0)
  have he : r + α 2 + α 1 + α 0 = r + order α := by unfold order; omega
  rwa [he] at h

theorem several_bound (hX : ∀ σ, |X σ| ≤ B) (α : Fin 3 → ℕ) (σ : SpinConfiguration 2) :
    |several α X σ| ≤ 2^order α * B := by
  have h := iterate_bound (iterate_bound (iterate_bound hX 2 (α 2)) 1 (α 1)) 0 (α 0) σ
  refine h.trans_eq ?_
  unfold order
  ring

theorem several_move (a : Site) (α : Fin 3 → ℕ) (X : Observable) :
    move a (several α X) = several α (move a X) := by
  simp only [several,move_iterate]

theorem several_zero (X : Observable) : several 0 X = X := rfl

/-- One axis can be applied last. -/
theorem several_axis (α : Fin 3 → ℕ) (i : Fin 3) (X : Observable) :
    several α X = (step i)^[α i] (several (Function.update α i 0) X) := by
  have hc (i j : Fin 3) (m n : ℕ) (Y : Observable) :
      (step i)^[m] ((step j)^[n] Y) = (step j)^[n] ((step i)^[m] Y) :=
    ((step_comm i j).iterate_iterate m n) Y
  fin_cases i
  · simp [several]
  · simp only [several,Fin.mk_one,Function.update_self,ne_eq,zero_ne_one,not_false_eq_true,
      Function.update_of_ne,Fin.reduceEq,Function.iterate_zero,id_eq]
    exact hc 0 1 _ _ _
  simp only [several,Fin.reduceFinMk,Function.update_self,ne_eq,Fin.reduceEq,not_false_eq_true,
    Function.update_of_ne,Function.iterate_zero,id_eq]
  rw [hc 1 2,hc 0 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
