module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Distribution
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Reconstruction
public import NonzeroQFT.EuclideanTranslationTest

/-! Transport the scalar distribution record along the unique component
word. The common-vacuum field is supplied by the joint vacuum API. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translateTest translateTest_apply)

variable (R : WightmanFamily 2)

theorem spectrum : JointSpectralSupport (W R) := by
  intro n _
  obtain ⟨w,hc,hl,hg,hf⟩ := R.axioms.spectral n
  exact ⟨⟨hl.mk' _,hc⟩,hg,hf⟩

theorem multiplet (hg : LinearGrowth R.W) : IsWightmanMultiplet (W R) where
  normalized _ := R.axioms.normalized
  hermitian n _ := R.axioms.hermitian n
  growth := by
    obtain ⟨w,A,B,hw,hA,hB,he⟩ := hg
    exact ⟨w,A,B,hw,hA,hB,fun n hn _ => he n hn⟩
  translation n _ a f g h := (R.axioms.invariant.1 n a f g h).symm
  lorentz n _ L hL f g h := (R.axioms.invariant.2 n L hL f g h).symm
  positive := positive R
  locality n _ := R.axioms.locality n
  cluster := by
    intro n m _ _ f g ε hε
    obtain ⟨B,hB,h⟩ := R.axioms.cluster n m f g ε hε
    refine ⟨B,hB,fun a ha hb t ht => h a ha hb (translateTest (-a) g) ?_ t ?_⟩
    · intro x
      simp only [translateTest_apply,sub_eq_add_neg]
    · intro x
      simp only [translateTest_apply,ht,sub_eq_add_neg]
  spectral := spectrum R
  vacuum := Vacuum.hasCommonVacuum (fun _ => R.axioms.normalized)
    (fun n _ => R.axioms.hermitian n) (positive R) (fun n _ => R.axioms.locality n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar
end
