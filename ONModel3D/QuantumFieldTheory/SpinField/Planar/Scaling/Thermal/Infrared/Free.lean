module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Ginibre
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Monotonicity of a positive magnetic second moment from the free
box to the whole-lattice state at the same temperature. The support
condition is necessary since the finite law has a fixed exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Collision.Removal MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram NonGaussian.Bridge.Arm
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {β : ℝ} {Λ : Finset Site}

private theorem site_le (hβ : 0 ≤ β) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    (value (XY.freeLaw β Λ) [spin x] [spin y]).re ≤
      (value (XY.freeState β) [spin x] [spin y]).re := by
  let p := XY.evaluation (⟨x, hx⟩ : ↥Λ) / XY.evaluation (⟨y, hy⟩ : ↥Λ)
  have h := XY.readings_le_free_cluster hβ le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (XY.freeState_cluster β) p 1
  rw [XY.readings_charge_one, XY.readings_charge_one, ← readCharge_moment,
    ← readCharge_moment, show relabel Subtype.val p = XY.evaluation x / XY.evaluation y by
      simp only [p, map_div, relabel_evaluation]] at h
  change (siteMoment (XY.freeLaw β Λ) [x] [y]).re ≤ (siteMoment (XY.freeState β) [x] [y]).re
  simpa only [siteMoment_re, labels_cons, labels_nil, mul_one] using h

private theorem left_sum (ν : State) (q : Test) (w : Site → ℝ) (s : Finset Site) :
    (value ν [∑ x ∈ s, w x • spin x] [q]).re =
      ∑ x ∈ s, w x * (value ν [spin x] [q]).re := by
  induction s using Finset.induction_on with
  | empty => simp [value]
  | @insert x s hx ih =>
    have he := value_left ν [] [] [q] (spin x) (∑ y ∈ s, w y • spin y) (w x) 1
    simp only [List.nil_append, one_smul, Complex.ofReal_one, one_mul] at he
    rw [Finset.sum_insert hx, Finset.sum_insert hx, he, Complex.add_re,
      Complex.re_ofReal_mul, ih]

private theorem right_sum (ν : State) (p : Test) (w : Site → ℝ) (s : Finset Site) :
    (value ν [p] [∑ x ∈ s, w x • spin x]).re =
      ∑ x ∈ s, w x * (value ν [p] [spin x]).re := by
  induction s using Finset.induction_on with
  | empty => simp [value]
  | @insert x s hx ih =>
    have he := value_right ν [p] [] [] (spin x) (∑ y ∈ s, w y • spin y) (w x) 1
    simp only [List.nil_append, one_smul, Complex.ofReal_one, one_mul] at he
    rw [Finset.sum_insert hx, Finset.sum_insert hx, he, Complex.add_re,
      Complex.re_ofReal_mul, ih]

theorem free_moment_le (hβ : 0 ≤ β) {S : LatticeFamily} (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) {f g : RealTest} (hf : Window f) (hg : Window g)
    (hs : ∀ x ∉ Λ, f (latticePoint a.val x) = 0 ∧ g (latticePoint a.val x) = 0) :
    (moment (law (XY.freeLaw β Λ) S z a) [f] [g]).re ≤
      (moment (law (XY.freeState β) S z a) [f] [g]).re := by
  have ht (x : Site) (hx : x ∉ Λ) :
      f (OrderedPhase.samplePoint (inverseMesh a) x) = 0 ∧
      g (OrderedPhase.samplePoint (inverseMesh a) x) = 0 := by
    rw [samplePoint_inverseMesh]
    exact hs x hx
  simp only [← sample_value _ hS, List.map_cons, List.map_nil,
    sample_sum hS z a f Λ (fun x hx => (ht x hx).1),
    sample_sum hS z a g Λ (fun x hx => (ht x hx).2), left_sum, right_sum]
  have hw := mul_nonneg (pow_nonneg a.property.le 3) (z a).property.le
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (site_le hβ hy hx) (mul_nonneg hw (hf.2 _))) (mul_nonneg hw (hg.2 _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
