module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Density

/-! Independent standard Gaussian observations at a finite set of sites.
See center/weaker.md and anisotropy/virtual.md for the record
variance and the use of one or two further observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

def phi (S : Finset T) (Y : T → ℝ) (x : S → ℝ) : ℝ :=
  ∏ i : S, gaussianPDFReal (Y i) 1 (x i)

def full (Y x : T → ℝ) : ℝ := ∏ i, gaussianPDFReal (Y i) 1 (x i)

def read (S : Finset T) (x : T → ℝ) : S → ℝ := fun i => x i

def project {S R : Finset T} (h : S ⊆ R) (x : R → ℝ) : S → ℝ :=
  fun i => x ⟨i.val,h i.property⟩

def extra (S R : Finset T) (x : R → ℝ) : ℝ :=
  ∑ i : R, if (i:T) ∈ S then 0 else |x i|

def signal (S : Finset T) (Y : T → ℝ) := ∑ i ∈ S, Y i ^ 2

def density (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) (x : S → ℝ) : ℝ :=
  ∫ ω, phi S (Y ω) x ∂ν

def law (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) : Measure (S → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (density S ν Y x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
