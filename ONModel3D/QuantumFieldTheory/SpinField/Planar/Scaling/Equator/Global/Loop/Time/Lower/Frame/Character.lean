module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Regular
import Mathlib.Tactic.FinCases

/-! A countable family of admissible characters cuts out the magnetic support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart combine joint)
open scoped Classical

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    (q : Chart (Fin 4) C X)

private def fill {p : ℕ → Prop} (z : {n // p n} → Circle) (n : ℕ) : Circle :=
  if h : p n then z ⟨n,h⟩ else 1

private theorem vec (i : Quad) : ![i 0,i 1,i 2,i 3] = i := by
  funext j
  fin_cases j <;> rfl

/-- A character that is trivial on the support detects any excluded tuple
of positive labels. Extend it by one at dormant labels. -/
theorem witness (c : C) (h : Regular q c) (i : Quad)
    (hp : Present q c i) (hn : table q c i ≠ true) :
    ∃ z : Phase, Respects (table q c) z ∧ Moves i z := by
  let P := fun k => q.slot k c
  let ℓ := fun k => label q k c
  let a (v : Quad) (hv : Present q c v) (k : Fin 4) : Atom P ℓ k := ⟨v k,hv k⟩
  have ht (v : Quad) (hv : Present q c v) :
      discrete (table q c) (a v hv 0) (a v hv 1) (a v hv 2) (a v hv 3) ↔
        table q c v = true := by
    change table q c ![v 0,v 1,v 2,v 3] = true ↔ _
    rw [vec]
  obtain ⟨w,x,y,z,hs,hfar⟩ := separate h.complete h.rectangle (mt (ht i hp).mp hn)
  let u : Phase := ![fill w,fill x,fill y,fill z]
  have hv (v : Quad) (hh : Present q c v) :
      value u v = w (a v hh 0) * x (a v hh 1) * y (a v hh 2) * z (a v hh 3) := by
    change fill w (v 0) * fill x (v 1) * fill y (v 2) * fill z (v 3) = _
    simp only [fill,dite_eq_left (hh 0),dite_eq_left (hh 1),dite_eq_left (hh 2),dite_eq_left (hh 3),a]
  refine ⟨u,fun v hh => ?_,?_⟩
  · have hv' := present_of_table q c v hh
    rw [hv _ hv']
    exact hs _ _ _ _ ((ht _ hv').mpr hh)
  · unfold Moves
    rw [hv _ hp]
    exact hfar

/-- Families of slot phases that leave the support pointwise fixed. -/
structure Admissible (f : C → Phase) : Prop where
  measurable : Measurable f
  respects : ∀ c, Respects (table q c) (f c)

/-- The four factors evaluated at a sample of the conditional chart. -/
def weight (f : C → Phase) (z : C × (Fin 4 → X)) : Circle :=
  value (f z.1) (numbers q z.1 z.2)

theorem measurable_weight {f : C → Phase} (hf : Measurable f) : Measurable (weight q f) :=
  measurable_value.comp ((hf.comp measurable_fst).prodMk (measurable_numbers q))

theorem weight_on_event (h : Sections q) {f : C → Phase} (hf : Admissible q f) :
    ∀ᵐ z ∂q.law, z ∈ q.event → weight q f z = 1 := by
  apply (q.law_ae (q.measurable.imp
    (measurableSet_eq_fun (measurable_weight q hf.measurable) measurable_const))).mpr
  filter_upwards [table_match q h] with c hc
  filter_upwards [hc] with x hx
  exact fun hmem => hf.respects c _ (hx.mp hmem)

/-- A countable collection of measurable phase families detects all
nonmagnetic points, up to a single null set. -/
theorem separating (h : Sections q) :
    ∃ f : Quad → C → Phase, (∀ i, Admissible q (f i)) ∧
      ∀ᵐ z ∂q.law, z ∉ q.event → ∃ i, weight q (f i) z ≠ 1 := by
  choose g hm hs hw using phase_choice
  let f : Quad → C → Phase := fun i c => g i (table q c)
  have hf (i : Quad) : Admissible q (f i) := ⟨(hm i).comp (measurable_table q),fun c => hs i _⟩
  refine ⟨f,hf,?_⟩
  have hp : MeasurableSet {z | ∃ i, weight q (f i) z ≠ 1} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_eq_fun (measurable_weight q (hf i).measurable) measurable_const).compl
  apply (q.law_ae (q.measurable.compl.imp hp)).mpr
  filter_upwards [table_match q h, regular_ae q h] with c hc hr
  filter_upwards [hc,present_ae q c] with x hx hpos
  intro hn
  let i := numbers q c x
  have he : Moves i (f i c) := hw i _ (witness q c hr i hpos (mt hx.mpr hn))
  refine ⟨i,?_⟩
  change value (f i c) i ≠ 1
  intro heq
  unfold Moves at he
  simp [heq] at he
  exact (not_le_of_gt zero_lt_one) he

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
