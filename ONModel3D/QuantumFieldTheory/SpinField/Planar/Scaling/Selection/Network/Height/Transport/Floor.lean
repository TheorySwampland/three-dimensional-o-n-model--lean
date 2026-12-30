module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Physical

/-! Each measured charge has a ground vector in the full space.
The thermal exclusion tests place it strictly above three. The
same lower bound then works on all physical grids of the law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Equator.Peak.Wall.Width.Intrinsic
open Equator.Rigid.Special.Axis.Dilation (Space Speed core forward unit along_apply)
open Thermal.Dose.Transport.Physical (inversion scaling disk_standard radial radial_apply unitRadial unit_mem)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion Translation Point ofSpaceTime)
open UniqueCFT.Entropy.Planar (represent)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Diamond.Domain (vertical)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K}
    {R : ℝ → Motion H} {R' : ℝ → Motion K} {U : H ≃ₗᵢ[ℂ] K}

open Thermal.Dose.Transport.Physical (Heated fiber value value_heat value_norm value_smul)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Critical MeasureTheory NonGaussian

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {P : Set H} {C : Conjugation H} {A m : H →L[ℂ] H} {q : ℝ}

theorem Gap.floor (hg : Gap A q) (h : Heated M D P C A m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))
    (high : ∀ d ∈ (fiber h I hI).bottoms, 3 < d) :
    ∀ d ∈ (fiber h I hI).bottoms, q ≤ d := by
  let F := fiber h I hI
  rintro d ⟨χ,rfl⟩
  refine hg _ (high _ ⟨χ,rfl⟩) (value h I hI (F.ground χ)) ?_ ?_
  · apply norm_ne_zero_iff.mp
    rw [value_norm,F.unit]
    exact one_ne_zero
  · have he : F.heat (F.ground χ) = Real.exp (-(F.bottom χ)) • F.ground χ :=
      Module.End.mem_eigenspace_iff.mp (F.eigen χ)
    rw [← value_heat,he,value_smul,Complex.coe_smul]

theorem CommonGap.floor {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} (hg : CommonGap Q q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Uniqueness.ThermalInput ν S p hS) (hG : Grid Q G)
    (s : Space G T R) (a : Speed G T)
    (h : Heated M D P C (unitRadial (inversion a) (scaling a) (heat s.clock)) m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))
    (hc : Uniqueness.Checks ν S p Q (fiber h I hI)) :
    ∀ d ∈ (fiber h I hI).bottoms, q ≤ d :=
  (hg hG s a).floor h I hI (hc.high ht hν hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
