module

public import UniqueCFT.Entropy.Kosaki.GermSup

/-! The indicators of finite intersections determine a closed subspace containing
the entire (L^2) space of a joint record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Set
open UniqueCFT.Entropy.Kosaki (lpMeas_le_of_pi)

/-- Testing the finite intersections of a family of records suffices to control all
square-integrable functions on their joint record. -/
theorem lpMeas_iSup_le_of_inter {I E : Type*} [m : MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {W : Submodule ℝ (Lp ℝ 2 μ)}
    (D : I → MeasurableSpace E) (hD : ∀ i, D i ≤ m) (hW : IsClosed (W : Set (Lp ℝ 2 μ)))
    (hInter : ∀ (s : Finset I) (A : I → Set E), (∀ i ∈ s, MeasurableSet[D i] (A i)) →
      ∀ hs : MeasurableSet (⋂ i ∈ s, A i), indicatorConstLp 2 hs (measure_ne_top μ _) (1 : ℝ) ∈ W) :
    lpMeas ℝ ℝ (⨆ i, D i) 2 μ ≤ W := by
  let _ : CompleteSpace W := hW.isComplete.completeSpace_coe
  let S := piiUnionInter (fun i => {A | MeasurableSet[D i] A}) (univ : Set I)
  have hS : MeasurableSpace.generateFrom S = ⨆ i, D i :=
    (generateFrom_piiUnionInter_measurableSet D (univ : Set I)).trans iSup_univ
  have hπ : IsPiSystem S :=
    isPiSystem_piiUnionInter _ (fun i => @MeasurableSpace.isPiSystem_measurableSet E (D i)) _
  have hu : univ ∈ S := ⟨∅,by simp,fun _ => univ,by simp,by simp⟩
  refine lpMeas_le_of_pi (iSup_le hD) hS hπ hu ?_
  rintro _ ⟨s,_,A,hA,rfl⟩ hs
  exact hInter s A hA hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
