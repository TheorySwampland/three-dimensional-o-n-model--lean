module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit

/-! # Whole-plane preparations by finite angular matrices and positive heat -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

open Ultra

def InBox (t : ℕ → ℝ) (R : ℝ) (i : ℕ) (B : Finset Sweep.Site) : Prop :=
  ∀ x ∈ B, ∀ j : Fin 2, |(x j : ℝ)| ≤ R * Real.exp (t i)

/-- Whole-plane operators cut out by genuine finite digit matrices,
with a common norm bound and a common physical box. -/
def FiniteReading (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ)
    (T : operators (family ν)) : Prop :=
  ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ i : ℕ, ∃ B : Finset Sweep.Site,
    InBox t R i B ∧ Edge.Fixed hν B K (T.val i)

/-- A finite sequence of genuine matrix insertions and strictly positive
heat gaps, ending at the observation plane. -/
inductive Discrete (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) :
    sections (family ν) → Prop where
  | vacuum : Discrete hν t (Plane.vacuum ν)
  | delay {ξ : sections (family ν)} (hx : Discrete hν t ξ) {s : ℝ} (hs : 0 < s) :
      Discrete hν t (act (wholePower (step hν) (step_norm hν) (count t s)) ξ)
  | insert {ξ : sections (family ν)} (hx : Discrete hν t ξ) {s : ℝ} (hs : 0 < s)
      {T : operators (family ν)} (hT : FiniteReading hν t T) :
      Discrete hν t (act (wholePower (step hν) (step_norm hν) (count t s)) (act T ξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
