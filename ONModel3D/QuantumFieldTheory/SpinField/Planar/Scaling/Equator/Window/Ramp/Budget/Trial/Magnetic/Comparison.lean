module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Refinement

/-! # Comparing the two possible new readings

With a common old record, the new angle test and the two-bit test
both read the change of their own conditional density after P is
revealed. The old record may already include spins in P. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Channel.State} {U J P Q : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem inside_record (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) : Inside U (labels (White.labels J D) A) := by
  apply inside_labels.mpr
  refine ⟨?_,ha⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨i,hmem,rfl⟩ := mem_image.mp hi
    exact hj hmem
  obtain ⟨i,hmem,rfl⟩ := mem_image.mp hi
  exact hd i hmem

theorem truth_record (P J : Finset Site) (D : Finset White.Tag) (A : Finset Tag) :
    old (truth P) ∪ labels (White.labels J D) A = labels (White.labels (J ∪ P) D) A := by
  simp only [labels,White.labels,truth_union,old_union]
  ac_rfl

theorem cmi_truth (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : P ⊆ U) (hq : Q ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (h : Disjoint P Q) :
    cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (old (truth Q)) =
      ∫ p, Real.log (nextDensity ν X U (J ∪ P) D A p Q (read Q p.1.1) /
        nextDensity ν X U J D A p Q (read Q p.1.1)) ∂law ν X A := by
  have hb : (old (truth P) ∪ labels (White.labels J D) A ∪ old (truth Q)).toRight ⊆ A := by
    rw [truth_record,union_comm,truth_record,labels_right]
  rw [cmi_log X hν (inside_truth.mpr hp) (inside_record hj hd ha) (inside_truth.mpr hq)
    (old_disjoint (truth_disjoint h)) hb]
  simp only [truth_record,conditional_truth]

theorem cmi_fresh (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hs : j.2.1 ⊆ U) (hn : j ∉ A) :
    cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (fresh {j}) =
      ∫ p, Real.log (Relay.law (prediction ν X U (J ∪ P) D A p j) (p.2 j) /
        Relay.law (prediction ν X U J D A p j) (p.2 j)) ∂law ν X (insert j A) := by
  have hc : Inside U (fresh {j}) :=
    inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hs
  have hb : (old (truth P) ∪ labels (White.labels J D) A ∪ fresh {j}).toRight ⊆ insert j A := by
    rw [truth_record,labels,union_assoc,← fresh_union,union_comm A,singleton_union]
    exact (labels_right _ _).le
  rw [cmi_log X hν (inside_truth.mpr hp) (inside_record hj hd ha) hc (old_fresh ..) hb]
  simp only [truth_record,conditional_fresh ν X U _ D hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
