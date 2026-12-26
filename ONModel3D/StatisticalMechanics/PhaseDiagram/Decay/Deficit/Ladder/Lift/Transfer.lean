module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Label
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Start
import Mathlib.Algebra.Order.Star.Real

/-! The endpoint lift and its transpose with the shape and factorial weights restored.
One lift is used for the old slots and one for each number of inserted slots, on both sides of
a marked pair. See positive/insert.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Finset Matrix Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Old Full)

variable {V C : Type} [Fintype V] [DecidableEq V] {K J n d : ℕ} (site : Fin K → V) (m : ℕ)

/-- The matrix of the endpoint lift for a family of orders. -/
def transfer (J : ℕ) (r : Fin n → ℕ) : Matrix (Pool V K r) (Cell J K V) ℝ :=
  spread cell (fun z => label z.2) (base site m) (fun z => fraction site m z.2)

theorem top_transfer {r : Fin n → ℕ} (hr : Function.Injective r) :
    top (transfer site m J r) ≤ 1 := by
  refine top_spread cell_injective fun a => ?_
  rw [fiber_pool site m hr]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- The shape weight with the factorial and the power of the radius, before the endpoint. -/
def scale (Λ : Scale V) {r : ℕ} (x : Fin r → V) : ℝ :=
  √(square Λ.A Λ.L Λ.T Λ.height Λ.v x)

/-- The square root of the product of the endpoint masses, for live slots. -/
def liveWeight {r : ℕ} (j : ℕ) (z : Fin r → Slot V K) : ℝ :=
  if j < stop z then fraction site m z else 0

open scoped Classical in
/-- Labelled rows in the finer space. -/
def rows (r : Fin n → ℕ) (Λ : Scale V) (I : Option (Set V)) (j : ℕ)
    (F : Entry V → C → ℝ) : Matrix (Pool V K r) C ℝ :=
  Matrix.of fun z c => if Marked I (sites z.2) then
    liveWeight site m j z.2 * scale Λ (sites z.2) * F (label z.2).1 c else 0

open scoped Classical in
/-- Labelled rows on the original endpoint space. -/
def cellRows (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : ℕ)
    (F : Entry V → C → ℝ) : Matrix (Cell J K V) C ℝ :=
  Matrix.of fun a c => if j < Report.final a then
    labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I a * F (Report.table a) c else 0

open scoped Classical in
/-- The common function of the label, prior to the endpoint weights. -/
def profile (Λ : Scale V) (I : Option (Set V)) (j : ℕ) (F : Entry V → C → ℝ)
    (p : Entry V × ℕ) (c : C) : ℝ :=
  if j < p.2 ∧ Marked I p.1.2 then scale Λ p.1.2 * F p.1 c else 0

omit [Fintype V] in
theorem rows_eq (r : Fin n → ℕ) (Λ : Scale V) (I : Option (Set V)) (j : ℕ) (F : Entry V → C → ℝ) :
    rows site m r Λ I j F = Matrix.of
      (fun z c => fraction site m z.2 * profile Λ I j F (label z.2) c) := by
  ext z c
  simp only [rows, of_apply, profile, label, liveWeight]
  by_cases h : Marked I (sites z.2) <;> by_cases h1 : j < stop z.2 <;> simp [h,h1,mul_assoc]

omit [Fintype V] in
theorem cellRows_eq (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : ℕ) (F : Entry V → C → ℝ) :
    cellRows site m J Λ I j F =
      Matrix.of (fun a c => base site m a * profile Λ I j F (cell a) c) := by
  ext a c
  simp only [cellRows, of_apply, profile, cell, labelWeight, Report.table, scale, base, coef]
  rw [Real.sqrt_mul (square_nonneg Λ.v_pos _)]
  by_cases h : Marked I a.2.1 <;> by_cases h1 : j < Report.final a <;> simp [h,h1]
  ring

/-- The old tables: the lift of the original rows. -/
theorem rows_old (J : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : ℕ) (F : Entry V → C → ℝ) :
    rows site m (Fin.val : Fin (J+1) → ℕ) Λ I j F =
      transfer site m J Fin.val * cellRows site m J Λ I j F := by
  rw [rows_eq, cellRows_eq, transfer]
  symm
  refine spread_mul cell_injective ?_ ?_ _
  · intro z
    exact ⟨⟨z.1,sites z.2,⟨stop z.2,Nat.lt_succ_of_le (first_le _)⟩⟩,rfl⟩
  · intro a
    rw [fiber_pool site m Fin.val_injective, ite_eq_left ⟨a.1,rfl⟩]

/-- After an insertion of `d` slots the transpose of the lift returns the original rows.
The rows above order `J` are discarded and those below `d` vanish. -/
theorem rows_full (J d : ℕ) (Λ : Scale V) (I : Option (Set V)) (j : ℕ) (F : Entry V → C → ℝ)
    (h : ∀ a, a.1 < d → ∀ c, F a c = 0) :
    (transfer site m J (fun i : Fin (J+1) => d+i.val))ᵀ *
      rows site m (fun i : Fin (J+1) => d+i.val) Λ I j F = cellRows site m J Λ I j F := by
  rw [rows_eq, cellRows_eq, transfer]
  refine gather_mul _ fun a => ?_
  have hi : Function.Injective (fun i : Fin (J+1) => d+i.val) := fun i j h =>
    Fin.ext (Nat.add_left_cancel h)
  rw [fiber_pool site m hi]
  split_ifs with h1
  · exact .inl rfl
  · have ha : a.1.val < d := by
      by_contra! h2
      exact h1 ⟨⟨a.1.val-d,by omega⟩,Nat.add_sub_of_le h2⟩
    refine .inr ⟨rfl,fun c => ?_⟩
    simp only [profile, cell, h (Report.table a) ha, mul_zero]
    exact ite_self _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
