module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Packets

/-! A single Gaussian table rule on the whole family follows
from the two fixed-mesh tests. The same entries determine all
mixed limits and the same predictions determine visibility. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)}
    {η c C : ℝ} {e : ℕ → ℝ} {m : ℕ}

theorem construct (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hK : K ⊆ family S)
    (F : ∀ Q, Q ∈ K → Entries) (hF : d.Observations S K F)
    (hs : d.Series S K m e) (he : Summable e) (he' : ∀ j, 0 ≤ e j) :
    ∃ (D : ℝ) (f : Rule S K D), f.tensor = F ∧ f.Common ∧ f.Visible := by
  obtain ⟨r,hr⟩ := d.anchored hF
  let D := d.stepPrice m + ∑' j, e j
  have hD : 0 < D := add_pos_of_pos_of_nonneg (d.stepPrice_pos _) (tsum_nonneg he')
  let f : Rule S K D := {
    tensor := F
    table := fun b a z => d.column b a (d.selected m e r b a z)
    positive := hD
    samples := by
      intro Q hQ b a z h
      have ht := hr Q hQ b a z h
      obtain ⟨hv,hu⟩ := d.allowed hQ h hs ht
      exact d.sample_bound h.fine he he' ht hu hv }
  refine ⟨D,f,rfl,d.common f hF hS hg hη hc hK,?_⟩
  intro Q b a z h i j
  obtain ⟨hv,hu⟩ := d.allowed Q.property h hs (hr _ Q.property b a z h)
  exact (visible_of_approximate h hS hg hη hc hC (f.samples Q Q.property b a z h) i j
    (d.approximate h.fine he he' hu hv i j)).fit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
