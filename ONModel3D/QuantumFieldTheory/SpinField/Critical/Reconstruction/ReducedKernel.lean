module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Kernel
import OSReconstruction.Adapter.Wightman

/-! Fourier–Laplace continuation of every ordered component word.
The same kernel has the required compact-subset growth and the given
tempered boundary along every forward direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction

variable {N : ℕ+} (D : Reduced N)

def data (k : ℕ) (l : Fin (k+1) → Fin N) :
    OSIIReducedForwardTubeBoundaryData (D k l).boundaryDistribution :=
  (D k l).toSpectralData.toForwardTubeBoundaryData.congrBoundary
    (D k l).toSpectralData_reducedBoundaryDistribution

def kernel : (n : ℕ) → (Fin n → Fin N) → ComplexConfig 2 n → ℂ
  | 0, _ => fun _ => 1
  | k+1, l => (D.data k l).wickPairKernel

theorem holomorphic (n : ℕ) (l : Fin n → Fin N) :
    DifferentiableOn ℂ (D.kernel n l) (forwardTube 2 n) := by
  rw [tube_eq]
  cases n with
  | zero => exact differentiableOn_const _
  | succ k => exact (D.data k l).wickPairKernel_holomorphic

theorem forward {n : ℕ} {y : Config 2 n} (hy : ForwardDirection y) :
    y ∈ ForwardConeAbs 2 n := by
  rw [← inForwardCone_iff_mem_forwardConeAbs,← direction_eq]
  exact hy

theorem growth (n : ℕ) (l : Fin n → Fin N) : TubeGrowth (D.kernel n l) := by
  intro K hc hs
  cases n with
  | zero => exact ⟨1,0,one_pos,fun _ _ _ => by simp [kernel]⟩
  | succ k =>
    obtain ⟨C,p,hC,h⟩ := (D.data k l).wickPairKernel_compactSubsetGrowth K hc
      (fun _ hy => forward (hs hy))
    refine ⟨C,p,hC,fun x y hy => ?_⟩
    rw [approach_one]
    exact h x y hy

theorem boundary (n : ℕ) (l : Fin n → Fin N) :
    HasBoundaryValue (D.kernel n l) (D.full n l) := by
  intro f y hy
  cases n with
  | zero =>
    have hvol : (volume : Measure (Config 2 0)) = Measure.dirac 0 :=
      Measure.volume_pi_eq_dirac (x := 0)
    simp only [kernel,one_mul,hvol,integral_dirac,D.normalized]
    exact tendsto_const_nhds
  | succ k =>
    exact (D.data k l).wickPairKernel_boundaryValue y (forward hy) f

/-- The only Euclidean identification needed after spectral continuation. -/
def Recovers (M : MomentFamily N) : Prop :=
  ∀ (k : ℕ) (l : Fin (k+1) → Fin N) (f : ZeroTest 2 (k+1)),
    M (k+1) l f.val = ∫ x, D.kernel (k+1) l (wickRotate x) * f.val x

theorem wick {M : MomentFamily N} (hos : IsOSMultiplet M) (he : D.Recovers M) :
    IsJointWickPair M D.full := by
  refine joint_wick_of_entries ?_
    (fun n l => ⟨D.kernel n l,D.holomorphic n l,D.growth n l,D.boundary n l⟩)
  intro n l
  refine ⟨D.kernel n l,D.holomorphic n l,D.boundary n l,?_⟩
  cases n with
  | zero =>
    intro f
    have hvol : (volume : Measure (Config 2 0)) = Measure.dirac 0 :=
      Measure.volume_pi_eq_dirac (x := 0)
    simp only [hos.normalized,hvol,integral_dirac,kernel,one_mul]
  | succ k => exact he k l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
