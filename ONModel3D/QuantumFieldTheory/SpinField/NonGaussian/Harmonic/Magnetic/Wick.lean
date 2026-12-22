module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Gaussian

/-! Vanishing of the fourth cumulants implies the full magnetic Wick rule at every separated configuration. The probes are removed on the same realization in every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

open Critical.Rotation (probes)
open Pairing (pairSum)

def matrix (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ)
    (l : Fin k → Fin 2) (X : Config 2 k) (i j : Fin k) :=
  covariance ν v (l i) (l j) (X i) (X j)

def readings (X : Config 2 k) (l : Fin k → Fin 2) (m : ℕ) (i : Fin k) : SpinTest 2 :=
  componentTest (l i) (probes X m i)

def contractionPair (μ : FieldLaw 2) (X : Config 2 k) (l : Fin k → Fin 2)
    (m : ℕ) (i j : Fin k) :=
  ∫ ω, ω (readings X l m i) * ω (readings X l m j) ∂μ.toMeasure

theorem Realization.pair_limit (D : Realization ν v F) (h : Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hF : IsNormalized ν F) (l : Fin k → Fin 2) (hx : Function.Injective X)
    (i j : Fin k) (hij : i ≠ j) :
    Tendsto (fun m => (normal ν v)^2 * contractionPair D.law X l m i j) atTop
      (𝓝 (matrix ν v l X i j)) := by
  have hu := (D.located h hη hF (two h (l i) (l j) (hx.ne hij))).probe
  simpa only [contractionPair,readings,probes,matrix,smear,mixedMoment,
    Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hu

theorem wick (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (l : Fin k → Fin 2) (hx : Function.Injective X) :
    value ν v l X = pairSum (matrix ν v l X) Finset.univ := by
  obtain ⟨D⟩ := realize h hF
  have hd := hW.diagonal D.spin.mesh D.spin.convergence
  have hm := (D.located h hη hF (location h l hx)).probe
  have hc := contraction (D.pair_limit h hη hF l hx) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hc
  refine tendsto_nhds_unique hm (hc.congr fun m => ?_)
  exact congrArg ((normal ν v)^k * ·)
    (Pairing.vector_wick_of_diagonal h.free hF D.spin hd (readings X l m)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
