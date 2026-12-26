module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import Mathlib.Tactic

/-! Data for the conditional rotation estimates controlling fourth moments of block sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

open LayerBridge.Capacity (Changes)
open FixedCenter.Large.Sign (Blind)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

def residual (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  Radial.extensive σ - Sign.expectation (Sign.action β p h) Radial.extensive σ

def cov (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :=
  Sign.expectation (Sign.action β p h) (fun s => residual β p h s * Sign.axis s i) σ

def load (β : ℝ) (p : Site →+ T) (h : ℝ) (f : (T → Spin N) → T → ℝ)
    (σ : T → Spin N) (i : T) := Sign.field β p h σ i * f σ i

structure Input (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)
    (f C : (T → Spin N) → T → ℝ) (D : (T → Spin N) → T → T → ℝ) (K : ℝ) : Prop where
  continuous_f : ∀ i, Continuous (fun σ => f σ i)
  blind_f : ∀ i, Blind (0 : Fin N) (fun σ => f σ i)
  continuous_D : ∀ i j, Continuous (fun σ => D σ i j)
  changes_F : ∀ i, Changes 0 c (Pi.single i 1)
    (Sign.expectation (Sign.action β p h) Radial.extensive)
    (fun σ => Sign.axis σ i * f σ i)
  changes_load : ∀ i j, Changes 0 c (Pi.single i 1)
    (fun σ => load β p h f σ j) (fun σ => D σ i j)
  cond : ∀ σ i j, Sign.expectation (Sign.action β p h)
    (fun s => residual β p h s * D s i j) σ = C σ i * D σ i j
  integrable_C : ∀ i, Integrable (fun σ => C σ i ^ 4) (Ghost.law N β p h)
  fourth_C : ∀ i, (∫ σ, C σ i ^ 4 ∂Ghost.law N β p h) ≤ K
  fourth_cov : ∀ i, (∫ σ, cov β p h σ i ^ 4 ∂Ghost.law N β p h) ≤ K
  fourth_f : ∀ i, (∫ σ, f σ i ^ 4 ∂Ghost.law N β p h) ≤ K
  fourth_D : ∀ i, (∫ σ, (∑ j, |D σ i j|) ^ 4 ∂Ghost.law N β p h) ≤ K

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
