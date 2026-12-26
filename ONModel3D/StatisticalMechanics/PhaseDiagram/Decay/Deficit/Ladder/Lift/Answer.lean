module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Sheet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Deadline
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Split
import Mathlib.Tactic.FinCases

/-! The concrete row lift for low orders. Its endpoint and its mass are exactly those of
the later insertion. See positive/pinch.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] {K d : ℕ}
  (site : Fin K → V) (m : ℕ)

/-- Sites as one coordinate. -/
def unary (V : Type) : (Fin 1 → V) ≃ V where
  toFun x := x 0
  invFun x := ![x]
  left_inv x := by funext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Sites as a pair of coordinates. -/
def binary (V : Type) : (Fin 2 → V) ≃ V × V where
  toFun x := (x 0,x 1)
  invFun x := ![x.1,x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The optional first-slot test on one site. -/
def test (I : Option (Set V)) (x : V) : Prop := I.elim True fun I => x ∈ I

omit [Fintype V] [DecidableEq V] in
theorem marked_test [NeZero d] (I : Option (Set V)) (x : Fin d → V) :
    Marked I x ↔ test I (x 0) := by
  cases I
  · exact Iff.rfl
  · exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨NeZero.pos d,h⟩⟩

theorem sum_chart (e : (Fin d → V) ≃ C) (y : C) :
    ∑ z : Fin d → Slot V K with e (sites z) = y, fraction site m z ^ 2 ≤ 1 := by
  simp only [← Equiv.eq_symm_apply]
  exact sum_fraction_sq _ _ _

/-- Lifting a marked matrix into the split observation space. -/
def restrict (e : (Fin d → V) ≃ C) (P : C → Prop) (X : Matrix (Fin K) (Fin d → Slot V K) ℝ) :=
  Low.keep (fun _ z => P (e (sites z))) X

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
theorem restrict_add (e : (Fin d → V) ≃ C) (P : C → Prop)
    (X Y : Matrix (Fin K) (Fin d → Slot V K) ℝ) :
    restrict e P (X+Y) = restrict e P X + restrict e P Y := by
  ext j z
  simp only [restrict,Low.keep,of_apply,Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq C] in
theorem sheet_eq [NeZero d] {e : (Fin d → V) ≃ C} {p : C → V} (hp : ∀ x, p (e x) = x 0)
    (I : Option (Set V)) (τ : ℕ) {U : Fin K → (Fin d → V) → ℝ} {Y : Fin K → C → ℝ}
    (hy : ∀ j : Fin K, ∀ x, U j x = if j.val < τ then Y j (e x) else 0) :
    sheet site m I U = restrict e (fun x => test I (p x))
      (Low.answers τ (fun _ => 1) (deadline site m) (fraction site m) (e ∘ sites) Y) := by
  classical
  ext j z
  simp only [sheet,of_apply,tagged,kernel,liveWeight_deadline,hy,restrict,Low.keep,Low.answers,
    Function.comp_apply,marked_test,hp,one_mul]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,false_and,and_false,mul_zero,zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
