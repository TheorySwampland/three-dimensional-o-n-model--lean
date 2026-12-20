module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.WickEntry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tensor

/-! The empty and one-letter entries of any common Wick partner.
Real tensors are dense in the joint test space. Centering the vector
law therefore suffices for each complex one-point distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eq_of_eqOn_realTensors)

variable {N : ℕ+} {S : MomentFamily N} {μ : FieldLaw N} {W : JointDistribution 2 (Fin N)}

theorem empty_wick : WickEntry (fun f : ZeroTest 2 0 => f.val 0) (fun f => f 0) := by
  have hvol : (volume : Measure (Config 2 0)) = Measure.dirac 0 :=
    Measure.volume_pi_eq_dirac (x := 0)
  refine ⟨fun _ => 1, differentiableOn_const _,?_,?_⟩
  · intro f η _
    simp only [one_mul,hvol,integral_dirac]
    exact tendsto_const_nhds
  · intro f
    rw [hvol,integral_dirac,one_mul]

theorem wick_normalized (hos : IsOSMultiplet S) (hw : IsJointWickPair S W)
    (l : Fin 0 → Fin N) (f : Test 2 0) : W 0 l f = f 0 := by
  have he := wickEntry hw 0 l
  simp only [hos.normalized] at he
  exact congrFun (he.unique empty_wick) f

theorem moment_one_zero (hm : RepresentsMoments μ S)
    (hc : ∀ f : SpinTest N, (∫ ω, ω f ∂μ.toMeasure) = 0)
    (l : Fin 1 → Fin N) : S 1 l = 0 := by
  apply eq_of_eqOn_realTensors jointTensorDensity
  intro f t ht
  rw [hm.tensor l f t ht]
  simp only [mixedMoment,Fin.prod_univ_one,hc,Complex.ofReal_zero,zero_apply]

theorem wick_centered (hm : RepresentsMoments μ S) (hd : IsNondegenerate μ)
    (hw : IsJointWickPair S W) (i : Fin N) : W 1 (fun _ => i) = 0 :=
  zero_of_euclidean_zero hw fun f => by rw [moment_one_zero hm hd.1]; rfl

/-- No additional centering hypothesis is required at the real-time end. -/
theorem spin_limit_of_joint {ν : ProbabilityMeasure (SpinConfiguration N)}
    {F : Spacing → SpinConfiguration N → Field N} {a : ℕ → Spacing}
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (hd : IsNondegenerate μ) (hm : RepresentsMoments μ S) (hos : IsOSMultiplet S)
    (hw : IsJointWickPair S W) (hr : IsWightmanMultiplet W) :
    IsSpinLimit ν F a μ S W :=
  ⟨ha,hl,hd,hm,hos,hw,hr,wick_centered hm hd hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
