module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gauge
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units

/-! The inverse of one minus a propagator on the complement of its fixed
vectors. The fixed vectors and a normalization are added as a border. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology Ring

namespace Symbol

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {I J : Type*} [MeasurableSpace I]
    [MeasurableSpace J] [Countable I] [Countable J] [DiscreteMeasurableSpace I]
    [DiscreteMeasurableSpace J] [Nonempty I] [Nonempty J]

/-- One of two lists, extended by zero to both. -/
def elimPart (S : Symbol C hb o I) (T : Symbol C hb o J) (hS : S.weight = Weight.one)
    (hT : T.weight = Weight.one) : Bool → Symbol C hb o (I ⊕ J)
  | true => (S.pull (Sum.elim id fun _ => Classical.arbitrary I) .of_discrete).times
      (constant (Sum.elim (fun _ => 1) fun _ => 0) .of_discrete (K := 1) (by
        rintro (i | j)
        · exact norm_one.le
        · exact norm_zero.trans_le zero_le_one)) (pull_one hS _ _) rfl
  | false => (T.pull (Sum.elim (fun _ => Classical.arbitrary J) id) .of_discrete).times
      (constant (Sum.elim (fun _ => 0) fun _ => 1) .of_discrete (K := 1) (by
        rintro (i | j)
        · exact norm_zero.trans_le zero_le_one
        · exact norm_one.le)) (pull_one hT _ _) rfl

/-- Two countable lists of quantities as one list. -/
def elim (S : Symbol C hb o I) (T : Symbol C hb o J) (hS : S.weight = Weight.one)
    (hT : T.weight = Weight.one) : Symbol C hb o (I ⊕ J) :=
  Symbol.sum (elimPart S T hS hT) Weight.one fun k => by cases k <;> rfl

omit [Countable I] [Countable J] in
theorem elim_form (S : Symbol C hb o I) (T : Symbol C hb o J) (hS : S.weight = Weight.one)
    (hT : T.weight = Weight.one) (W : Family → ℝ) :
    (S.elim T hS hT).form W = Sum.elim (S.form W) (T.form W) := by
  funext k
  change ∑ k' : Bool, (elimPart S T hS hT k').form W k = _
  rw [Fintype.sum_bool]
  cases k with
  | inl i =>
    change S.form W i * 1 + T.form W _ * 0 = S.form W i
    rw [mul_one,mul_zero,add_zero]
  | inr j =>
    change S.form W _ * 0 + T.form W j * 1 = T.form W j
    rw [mul_one,mul_zero,zero_add]

end Symbol

variable {κ : Type*} [Fintype κ] {m : ℕ}

section

variable [MeasurableSpace κ]

/-- The part of the border which does not depend on the table. -/
def borderBase (l : Fin m → κ → ℝ) : ((κ ⊕ Fin m) → ℝ) →L[ℝ] (κ ⊕ Fin m) → ℝ :=
  ∑ i, cell (.inl i) (.inl i) + ∑ q : Fin m × κ, l q.1 q.2 • cell (.inr q.1) (.inl q.2)

/-- The part of the border which is linear in the table. -/
def borderLinear (κ : Type*) [Fintype κ] [MeasurableSpace κ] (m : ℕ) :
    Table.Map ((κ × κ) ⊕ (κ × Fin m)) →L[ℝ] ((κ ⊕ Fin m) → ℝ) →L[ℝ] (κ ⊕ Fin m) → ℝ :=
  assemble (Sum.elim (fun q => -cell (.inl q.1) (.inl q.2)) fun q => cell (.inl q.1) (.inr q.2))

/-- The border: one minus the propagator, the fixed vectors as columns and
the normalization as rows. -/
def border (l : Fin m → κ → ℝ) (x : Table.Map ((κ × κ) ⊕ (κ × Fin m))) :
    ((κ ⊕ Fin m) → ℝ) →L[ℝ] (κ ⊕ Fin m) → ℝ := borderBase l + borderLinear κ m x

theorem border_analytic (l : Fin m → κ → ℝ) {x : Table.Map ((κ × κ) ⊕ (κ × Fin m))}
    (h : IsUnit (border l x)) : AnalyticAt ℝ (fun x => (border l x)⁻¹ʳ) x := by
  obtain ⟨u,hu⟩ := h
  have h₁ : AnalyticAt ℝ (border l) x := analyticAt_const.add ((borderLinear κ m).analyticAt x)
  have h₂ : AnalyticAt ℝ Ring.inverse (border l x) := hu ▸ analyticAt_inverse u
  exact h₂.comp_of_eq h₁ rfl

open scoped Classical in
omit [MeasurableSpace κ] [Fintype κ] in
theorem cell_apply {ι : Type*} [Fintype ι] (i : κ) (j : ι) (y : ι → ℝ) (k : κ) :
    cell i j y k = if k = i then y j else 0 := by
  change y j * (Pi.single i (1:ℝ) : κ → ℝ) k = _
  rw [Pi.single_apply,mul_ite,mul_one,mul_zero]

theorem border_apply (l : Fin m → κ → ℝ) (x : Table.Map ((κ × κ) ⊕ (κ × Fin m)))
    (y : (κ ⊕ Fin m) → ℝ) (k : κ ⊕ Fin m) : border l x y k =
      ((∑ i, cell (.inl i) (.inl i) y k) + ∑ q : Fin m × κ, l q.1 q.2 * cell (.inr q.1) (.inl q.2) y k) +
        ((∑ q : κ × κ, x (.inl q) * -cell (.inl q.1) (.inl q.2) y k) +
          ∑ q : κ × Fin m, x (.inr q) * cell (.inl q.1) (.inr q.2) y k) := by
  rw [border,borderBase,borderLinear,assemble_apply,Fintype.sum_sum_type]
  simp only [_root_.add_apply,_root_.sum_apply,Pi.add_apply,Finset.sum_apply]
  rfl

/-- The upper rows of the bordered system. -/
theorem border_upper (l : Fin m → κ → ℝ) (x : Table.Map ((κ × κ) ⊕ (κ × Fin m)))
    (y : (κ ⊕ Fin m) → ℝ) (i : κ) : border l x y (.inl i) =
      y (.inl i) - ∑ j, x (.inl (i,j)) * y (.inl j) + ∑ g, x (.inr (i,g)) * y (.inr g) := by
  classical
  rw [border_apply]
  simp only [cell_apply,Sum.inl.injEq,reduceCtorEq,ite_false,mul_zero,Finset.sum_const_zero,add_zero,
    Fintype.sum_prod_type,mul_neg,mul_ite,Finset.sum_neg_distrib]
  rw [Finset.sum_ite_eq]
  simp [Finset.sum_ite_irrel,sub_eq_add_neg,add_assoc]

/-- The lower rows of the bordered system. -/
theorem border_lower (l : Fin m → κ → ℝ) (x : Table.Map ((κ × κ) ⊕ (κ × Fin m)))
    (y : (κ ⊕ Fin m) → ℝ) (g : Fin m) : border l x y (.inr g) = ∑ j, l g j * y (.inl j) := by
  classical
  rw [border_apply]
  simp [cell_apply,Fintype.sum_prod_type,Finset.sum_ite_irrel]

end

namespace Symbol

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {V : Family → ℝ} [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Nonempty κ] [NeZero m]

/-- The entries of the inverse of the bordered matrix. -/
def bordered (S : Symbol C hb o (κ × κ)) (T : Symbol C hb o (κ × Fin m))
    (hS : S.weight = Weight.one) (hT : T.weight = Weight.one) (hV : Steady C hb o V)
    (l : Fin m → κ → ℝ) (h : IsUnit (border l (bounded (Sum.elim (S.form V) (T.form V))))) :
    Symbol C hb o ((κ ⊕ Fin m) × (κ ⊕ Fin m)) :=
  (S.elim T hS hT).through rfl hV (fun x => (border l x)⁻¹ʳ)
    (border_analytic l (by rw [elim_form]; exact h)) fun q => entry q.1 q.2

end Symbol

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
