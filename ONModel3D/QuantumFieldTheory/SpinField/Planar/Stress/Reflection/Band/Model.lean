module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMoment

/-! The two-color sign model with wired endpoint components and free interior angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Critical.AxialComparison Construction.WallGate
open scoped unitInterval
variable {Ω S T : Finset Site}

/-- The endpoint identifications are made separately at the two ends
and for the two colors. The interior is left intact. -/
structure Model (Ω S T : Finset Site) where
  owner : Fin 2 → ↥Ω → ↥Ω
  left : ∀ i x, x.val ∈ S → (owner i x).val ∈ S
  right : ∀ i x, x.val ∈ T → (owner i x).val ∈ T
  inside : ∀ i x, x.val ∉ S ∪ T → owner i x = x
  coeff : Fin 2 → ↥Ω → ℝ
  bound : ∀ i x, coeff i x ∈ Set.Icc (0 : ℝ) 1
  unit : ∀ i x, x.val ∉ S ∪ T → coeff i x = 1

namespace Model

variable (M : Model Ω S T)

def start (i : Fin 2) (e : ↥(internalBonds Ω)) := M.owner i (Angle.start Ω e)

def stop (i : Fin 2) (e : ↥(internalBonds Ω)) := M.owner i (Angle.stop Ω e)

def base (i : Fin 2) (e : ↥(internalBonds Ω)) : ℝ :=
  let x := Angle.start Ω e
  let y := Angle.stop Ω e
  if x.val ∈ S ∪ T ∧ y.val ∈ S ∪ T then 0
  else betaChi * M.coeff i x * M.coeff i y

def coupling (p : ↥Ω → ℝ) (i : Fin 2) (e : ↥(internalBonds Ω)) : ℝ :=
  M.base i e * p (M.start i e) * p (M.stop i e)

def amplitude (S T : Finset Site) (i : Fin 2) (u : Pattern 2 Ω) (x : ↥Ω) : I :=
  if x.val ∈ S ∪ T then 1
  else if i = 0 then squaredAmplitude (u x) else unitInterval.symm (squaredAmplitude (u x))

def partition (p : ↥Ω → ℝ) (u : Pattern 2 Ω) : ℝ :=
  ∏ i : Fin 2, signPartition (M.start i) (M.stop i) (M.coupling p i) (amplitude S T i u)

def pair (p : ↥Ω → ℝ) (i : Fin 2) (a b : ↥Ω) (u : Pattern 2 Ω) : ℝ :=
  signReading (M.start i) (M.stop i) (M.coupling p i) ![a,b] (amplitude S T i u)

end Model

/-- One specified signed pair in the model after arbitrary sitewise
weakening, including at the free endpoint signs. -/
def OnePair (Ω S T : Finset Site) (δ : ℝ) : Prop :=
  ∀ M : Model Ω S T, ∀ p : ↥Ω → ℝ, (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (i : Fin 2) (a b : ↥Ω), a.val ∈ S → b.val ∈ T →
    (∫ u, M.partition p u * M.pair p i a b u ∂reference 2 Ω) ≤
      δ * ∫ u, M.partition p u ∂reference 2 Ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
