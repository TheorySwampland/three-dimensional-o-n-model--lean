module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Gibbs

/-!
# A normalized signed Gibbs functional

A candidate functional is linear on local internal scalars. Its output
belongs to one traceless cubic component and transforms covariantly.
No values outside this domain enter the uniqueness argument.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

/-- The structural identities of a signed functional in one cubic type
with fixed reference observable `U`. -/
structure IsTensorDual (c : Part) (U : Observable) (L : Observable → Tensor) : Prop where
  linear : ∀ {X Y : Observable}, IsScalarProbe X → IsScalarProbe Y → ∀ a b : ℝ,
    L (a • X + b • Y) = a • L X + b • L Y
  symmetric : ∀ {X}, IsScalarProbe X → (L X).IsSymm
  component : ∀ {X}, IsScalarProbe X → tracelessComponent (L X) c = L X
  rotate : ∀ {X}, IsScalarProbe X → ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    L (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) =
      cubeMatrix π s * L X * (cubeMatrix π s).transpose
  gibbs : ∀ {X}, IsScalarProbe X → ∀ Λ : Finset Site, L (gibbsAverage Λ X) = L X
  normalized : L U = polarization c

theorem Calibrated.isTensorDual {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν) (c : Part) :
    IsTensorDual c (template Δ B z (D.base c) (polarization c)) (dualTensor D c) where
  linear hX hY := h.dualTensor_linear c hX hY
  symmetric _ := dualTensor_symmetric _ _ _
  component hX := h.dualTensor_component c hX
  rotate hX := h.dualTensor_rotate c hX
  gibbs hX := h.dualTensor_gibbsAverage hν c hX
  normalized := (h.dualTensor_reference c (polarization_symm c)).trans
    (tracelessComponent_polarization c)

variable {ι : Type} {X Y U : Observable} {c : Part} {L : Observable → Tensor}

theorem IsScalarProbe.zero : IsScalarProbe 0 :=
  ⟨.of_continuous continuous_const, ⟨0, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem IsScalarProbe.smul (hX : IsScalarProbe X) (a : ℝ) : IsScalarProbe (a • X) := by
  simpa only [zero_smul, add_zero] using hX.combination hX a 0

theorem IsScalarProbe.add (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    IsScalarProbe (X + Y) := by
  simpa only [one_smul] using hX.combination hY 1 1

theorem IsScalarProbe.sub (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    IsScalarProbe (X - Y) := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hX.combination hY 1 (-1)

theorem IsScalarProbe.sum (F : ι → Observable) (hF : ∀ i, IsScalarProbe (F i))
    (s : Finset ι) : IsScalarProbe (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hF i).add ih

namespace IsTensorDual

theorem map_zero (h : IsTensorDual c U L) : L 0 = 0 := by
  simpa only [zero_smul, add_zero] using h.linear .zero .zero 0 0

theorem map_smul (h : IsTensorDual c U L) (hX : IsScalarProbe X) (a : ℝ) :
    L (a • X) = a • L X := by
  simpa only [zero_smul, add_zero] using h.linear hX hX a 0

theorem map_add (h : IsTensorDual c U L) (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    L (X + Y) = L X + L Y := by
  simpa only [one_smul] using h.linear hX hY 1 1

theorem map_sub (h : IsTensorDual c U L) (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    L (X - Y) = L X - L Y := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using h.linear hX hY 1 (-1)

theorem map_sum (h : IsTensorDual c U L) (F : ι → Observable) (hF : ∀ i, IsScalarProbe (F i))
    (s : Finset ι) : L (∑ i ∈ s, F i) = ∑ i ∈ s, L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.map_add (hF i) (.sum F hF s), ih]

end IsTensorDual
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
