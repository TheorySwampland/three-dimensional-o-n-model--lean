module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Limit

/-! # Magnetic window polynomials on an annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

def shell (r : ℕ) : Finset Site := box (18*r) \ box (12*r-1)

structure Monomial (r : ℕ) where
  degree : ℕ
  color : Fin degree → Fin 2
  weight : Fin degree → Site → ℝ
  support : ∀ j x, x ∉ shell r → weight j x = 0

structure Poly (r : ℕ) where
  size : ℕ
  coeff : Fin size → ℝ
  term : Fin size → Monomial r

variable {r : ℕ}

def Monomial.eval (P : Monomial r) : Observable :=
  fun σ => ∏ j, Signal.field (box (18*r)) (P.weight j) (P.color j) σ

def Poly.eval (P : Poly r) : Observable :=
  fun σ => ∑ i, P.coeff i * (P.term i).eval σ

structure Monomial.Bound (P : Monomial r) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (d : ℕ) (C : ℝ) : Prop where
  degree : P.degree ≤ d
  weight : ∀ j x, |P.weight j x| ≤ C / Report.unit ν r

structure Poly.Bound (P : Poly r) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (d : ℕ) (C : ℝ) : Prop where
  size : P.size ≤ d
  coeff : ∀ i, |P.coeff i| ≤ C
  term : ∀ i, (P.term i).Bound ν d C

def Monomial.OddBoth (P : Monomial r) : Prop :=
  ∀ i : Fin 2, Odd (Finset.univ.filter fun j => P.color j = i).card

def Poly.OddBoth (P : Poly r) : Prop :=
  ∀ i, P.coeff i ≠ 0 → (P.term i).OddBoth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
