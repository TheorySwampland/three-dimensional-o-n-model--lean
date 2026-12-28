module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Centers

/-! The order condition is a Borel set of tuples. The product
of final inverse cubes is Borel on the whole configuration space,
including configurations with coincident labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Finset E} {x y : Ω → E}
variable {n : ℕ} {X : Ω → Fin n → E}

theorem Centers.allowed (h : Centers S) (c : ℝ) (hy : Measurable y) :
    MeasurableSet {i | Admits c (S i) (y i)} :=
  h.all (fun i z => c * radius (S i) z ≤ dist (y i) z)
    (fun z hz => measurableSet_le (measurable_const.mul (h.rad z hz)) (hy.dist hz))

theorem Centers.legal (h : Centers S) (c : ℝ) (hx : ∀ j, Measurable (fun i => X i j)) :
    MeasurableSet {i | Legal c (S i) (X i)} := by
  induction n generalizing S with
  | zero => simp [Legal]
  | succ n ih =>
    have ht := ih (X := fun i => Fin.tail (X i)) (h.adjoin (hx 0)) (fun j => hx j.succ)
    simp only [Legal]
    exact (h.allowed c (hx 0)).inter ht

theorem Centers.final (h : Centers S) (hx : ∀ j, Measurable (fun i => X i j)) :
    Centers (fun i => finish (S i) (X i)) := by
  induction n generalizing S with
  | zero => simpa [finish]
  | succ n ih =>
    have ht := ih (X := fun i => Fin.tail (X i)) (h.adjoin (hx 0)) (fun j => hx j.succ)
    convert ht using 1
    funext i
    rw [← finish_cons,Fin.cons_self_tail]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Centers.measured (h : Centers S) : Measurable (fun i => price (S i)) :=
  h.product (fun i z => weight (radius (S i) z))
    (fun z hz => (h.rad z hz).inv.pow_const _)

theorem legal_measurable (c : ℝ) (n : ℕ) :
    MeasurableSet {x : Fin n → E | Legal c ∅ x} :=
  Centers.empty.legal (X := id) c measurable_pi_apply

theorem price_measurable (n : ℕ) :
    Measurable (fun x : Fin n → E => price (finish ∅ x)) :=
  (Centers.empty.final (X := id) measurable_pi_apply).measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
