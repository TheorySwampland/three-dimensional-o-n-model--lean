module

public import ONModel3D.StatisticalMechanics.LeeYang.Signal
public import ONModel3D.StatisticalMechanics.LeeYang.Beam

/-! The wave symbol for a common nonnegative site profile. The remaining
real field and diagonal penalties enter the sphere partition through
continuity/cone-source.md, lines 69–83 and 102–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I]

def projection (f : I → ℝ) (j : Fin N) (σ : I → Spin N) : ℝ :=
  ∑ i, f i * (σ i).val j

def energy (f : I → ℝ) (c : Fin N → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ j, (c j * projection f j σ)^2

def coeffField (a : Fin N) (h : I → Fin N → ℝ) : Axis I N → ℝ
  | none => 1
  | some (i,j) => if j = a then 0 else h i j

def linearField (a : Fin N) (h : I → Fin N → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase a, h i j * (σ i).val j

def gain {E : Type*} [Fintype E] (a : Fin N) (b : Axis I N → ℝ)
    (v : E → Axis I N → ℝ) (σ : I → Spin N) : ℂ :=
  (∑ j, (signal a (v j) σ)^2) - (signal a b σ)^2

def spatial (a : Fin N) (f : I → ℝ) (c : Fin N → ℝ) (j : Fin N) : Axis I N → ℝ :=
  (if j = a then (0:ℝ) else c j) • beam f j

def bias (i : I) (j : Fin N) (σ : I → Spin N) : ℝ := (σ i).val j

def partition (H : (I → Spin N) → ℝ) : ℝ := ∫ σ, Real.exp (H σ) ∂prior I N

def mean (H F : (I → Spin N) → ℝ) : ℝ :=
  (∫ σ, F σ * Real.exp (H σ) ∂prior I N) / partition H

def covariance (H F G : (I → Spin N) → ℝ) : ℝ :=
  mean H (fun σ => F σ * G σ) - mean H F * mean H G

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
