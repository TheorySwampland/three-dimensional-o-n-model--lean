module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Step

/-! Moving a signed list of edge charges, allowing repeated edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram

variable {V E : Type} (χ : E → XY.Charge V)

def route (χ : E → XY.Charge V) (l : List (E × Bool)) : XY.Charge V :=
  (l.map fun e => if e.2 then χ e.1 else (χ e.1)⁻¹).prod

theorem route_nil : route χ [] = 1 := by simp [route]

theorem route_cons (e : E) (b : Bool) (l : List (E × Bool)) :
    route χ ((e, b) :: l) = (if b then χ e else (χ e)⁻¹) * route χ l := by
  simp [route]

theorem route_append (l m : List (E × Bool)) :
    route χ (l ++ m) = route χ l * route χ m := by simp [route]

variable [DecidableEq E] {A B : E → ℝ}

theorem boost_budget (A : E → ℝ) (e : E) (b : Bool) (x : ℝ) (l : List (E × Bool)) (i : E) :
    boost A e x i + ((l.map Prod.fst).count i : ℝ) * x =
      A i + ((((e, b) :: l).map Prod.fst).count i : ℝ) * x := by
  by_cases h : e = i <;> simp [boost, h]
  ring

variable [Fintype V] [Fintype E]

theorem transport (hA : ∀ e, 0 ≤ A e) {x : ℝ} (hx : 0 ≤ x) (p : XY.Charge V)
    (l : List (E × Bool))
    (hB : ∀ e, A e + ((l.map Prod.fst).count e : ℝ) * x ≤ B e) :
    XY.coefficient χ A p * (x / 2) ^ l.length ≤ XY.coefficient χ B (p * route χ l) := by
  induction l generalizing A p with
  | nil =>
    simpa only [List.length_nil, pow_zero, mul_one, route_nil] using
      Large.Lift.coefficient_mono χ hA (by simpa using hB : ∀ e, A e ≤ B e) p
  | cons a l ih =>
    obtain ⟨e, b⟩ := a
    rw [route_cons, ← mul_assoc p, List.length_cons, pow_succ', ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (step χ hA e b p hx) (by positivity)).trans
      (ih (fun i => (hA i).trans (le_boost A e hx i)) _
        fun i => (boost_budget A e b x l i).trans_le (hB i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
