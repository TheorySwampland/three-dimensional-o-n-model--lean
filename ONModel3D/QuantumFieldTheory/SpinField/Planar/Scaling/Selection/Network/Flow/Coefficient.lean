module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! The dual matrix of the templates, the coefficients of the update and the
solution of the equation of the period as quantities of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Topology

theorem Weight.one_mul_one {P : Type*} [MeasurableSpace P] :
    (Weight.one : Weight P).mul Weight.one = Weight.one := by
  have h₁ : (fun _ : P => (1:ℝ) * 1) = fun _ => 1 := funext fun _ => mul_one 1
  have h₂ : (fun _ : P => (0:ℝ) + 0) = fun _ => 0 := funext fun _ => add_zero 0
  unfold Weight.mul Weight.one
  simp only [h₁,h₂]

instance {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] : DiscreteMeasurableSpace (α ⊕ β) :=
  ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩

namespace Symbol

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {P : Type*} [MeasurableSpace P]

/-- The product of two quantities without weight. -/
def times (S T : Symbol C hb o P) (hS : S.weight = Weight.one) (hT : T.weight = Weight.one) :
    Symbol C hb o P :=
  { S.mul T with
    weight := Weight.one
    eval := by
      have h : (S.mul T).weight = Weight.one := by
        change S.weight.mul T.weight = _
        rw [hS,hT,Weight.one_mul_one]
      exact h ▸ (S.mul T).eval }

theorem pull_one {Q : Type*} [MeasurableSpace Q] {S : Symbol C hb o Q} (h : S.weight = Weight.one)
    (σ : P → Q) (hσ : Measurable σ) : (S.pull σ hσ).weight = Weight.one := by
  change S.weight.pull σ hσ = _
  rw [h]
  rfl

/-- Finitely many coordinates of an analytic vector which depends on
countably many quantities. -/
def through {I J E : Type*} [MeasurableSpace I] [MeasurableSpace J] [Countable I] [Fintype J]
    [DiscreteMeasurableSpace I] [DiscreteMeasurableSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Symbol C hb o I) (hS : S.weight = Weight.one) {V : Family → ℝ} (hV : Steady C hb o V)
    (g : Table.Map I → E) (hg : AnalyticAt ℝ g (bounded (S.form V))) (l : J → E →L[ℝ] ℝ) :
    Symbol C hb o J :=
  S.apply hS hV (f := fun x => collect l (g x)) (((collect l).analyticAt _).comp hg)

theorem through_form {I J E : Type*} [MeasurableSpace I] [MeasurableSpace J] [Countable I]
    [Fintype J] [DiscreteMeasurableSpace I] [DiscreteMeasurableSpace J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Symbol C hb o I) (hS : S.weight = Weight.one) {V : Family → ℝ}
    (hV : Steady C hb o V) (g : Table.Map I → E) (hg : AnalyticAt ℝ g (bounded (S.form V)))
    (l : J → E →L[ℝ] ℝ) (W : Family → ℝ) (j : J) :
    (S.through hS hV g hg l).form W j = l j (g (bounded (S.form W))) := collect_apply _ _ _

theorem times_form (S T : Symbol C hb o P) (hS : S.weight = Weight.one) (hT : T.weight = Weight.one)
    (W : Family → ℝ) (p : P) : (S.times T hS hT).form W p = S.form W p * T.form W p := rfl

end Symbol

namespace Frame

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (F : Frame κ)
    {r : ℕ} {o : F.Tables} {V : Family → ℝ}

/-- The matrix which is dual to the pairing of the templates. -/
def dual (hV : Steady F.cost F.period_pos o V)
    (h : IsUnit (matrix (bounded ((F.pairing o).form V)))) : F.Quantity o (κ × κ) :=
  (F.pairing o).inverse (F.pairing_weight o) hV h

/-- The coefficients of the update: a ladder followed by the dual matrix. -/
def rungs (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one) : F.Quantity o (ℕ × (κ × κ)) :=
  Symbol.sum (fun k : κ => ((F.ladders o).pull (fun p : ℕ × (κ × κ) => (p.1+1,(p.2.1,k)))
    .of_discrete).times (D.pull (fun p => (k,p.2.2)) .of_discrete) rfl
      (Symbol.pull_one hD _ _)) Weight.one fun _ => rfl

/-- Forget the compensation of the ladders. -/
def updateBound (n : ℕ) : ℝ := (1/2)^n * ‖(matrix : Table.Map (κ × κ) →L[ℝ] (κ → ℝ) →L[ℝ] κ → ℝ)‖

/-- One level of a sequence of matrices, with half of its compensation. -/
def level (n : ℕ) : Table.Map (ℕ × (κ × κ)) →L[ℝ] Table.Map (κ × κ) :=
  pullback (fun q => (n,q)) .of_discrete (fun _ => (1/2)^n) measurable_const (by positivity)
    fun _ => (abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)).le

theorem level_norm (n : ℕ) : ‖(level n : Table.Map (ℕ × (κ × κ)) →L[ℝ] _)‖ ≤ (1/2)^n :=
  pullback_norm _ _ _ _ _ _

/-- The update functional of a sequence of coefficients. -/
def functional (r : ℕ) : Table.Map (ℕ × (κ × κ)) →L[ℝ] Update (Fin r → ℝ) (κ → ℝ) :=
  gather (m := fun n => (matrix (κ := κ) (ι := κ)).comp (level n))
    (c := updateBound (κ := κ)) (fun n => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [updateBound,mul_comm]
      exact mul_le_mul_of_nonneg_right (level_norm n) (norm_nonneg _))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)

/-- The entries of the column and of the period matrix. -/
abbrev Unknown (κ : Type*) (r : ℕ) := (κ × Fin r) ⊕ (Fin r × Fin r)

/-- One entry of the column or of the period matrix. -/
def unknownEntry : Unknown κ r → (Update (Fin r → ℝ) (κ → ℝ) × Column (Fin r → ℝ) (κ → ℝ) ×
    ((Fin r → ℝ) →L[ℝ] Fin r → ℝ)) →L[ℝ] ℝ
  | .inl q => (entry q.1 q.2).comp ((ContinuousLinearMap.fst ℝ (Column (Fin r → ℝ) (κ → ℝ))
      ((Fin r → ℝ) →L[ℝ] Fin r → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
  | .inr q => (entry q.1 q.2).comp ((ContinuousLinearMap.snd ℝ (Column (Fin r → ℝ) (κ → ℝ))
      ((Fin r → ℝ) →L[ℝ] Fin r → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Solve the equation of the period. -/
def solution (S : F.Quantity o (ℕ × (κ × κ))) (hS : S.weight = Weight.one)
    (hV : Steady F.cost F.period_pos o V)
    (e : Chart.Equation (bounded (S.form V)) (Fin r → ℝ)
      (Update (Fin r → ℝ) (κ → ℝ) × Column (Fin r → ℝ) (κ → ℝ) × ((Fin r → ℝ) →L[ℝ] Fin r → ℝ))
      (Update (Fin r → ℝ) (κ → ℝ) × Column (Fin r → ℝ) (κ → ℝ) × ((Fin r → ℝ) →L[ℝ] Fin r → ℝ))) :
    F.Quantity o (Unknown κ r) :=
  S.through hS hV e.solution e.analytic unknownEntry

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
