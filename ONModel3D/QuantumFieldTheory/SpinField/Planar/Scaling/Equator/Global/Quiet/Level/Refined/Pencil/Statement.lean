module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Four

/-! Uniform cut and separation data for the two caps of a pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace

variable {a r u θ s b : ℝ} {w : ℂ} {x : Space}

open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

def V (F : ℝ → ℝ → Set ℂ) (a : ℝ) (z : ℝ × ℝ) := (orbit z)⁻¹ • F a z.2

structure Shape (n : ℕ) (C l a θ : ℝ) : Prop where
  first : Terminal.Cut n C θ a l (fun r => V base a (θ,r)) (fun r => V left a (θ,r))
  last : Terminal.Cut n C θ a l (fun r => V top a (θ,r)) (fun r => V wide a (θ,r))
  moves : Slice.Moving widths (fun r => V left a (θ,r))
  moves' : Slice.Moving widths (fun r => V top a (θ,r))
  gap : ∀ r ∈ widths, ∃ d : ℝ, 0 < d ∧ Cell.gap (V left a (θ,r)) (V top a (θ,r)) d

def Shapes : Prop :=
  ∃ n : ℕ, ∃ C ≥ (1:ℝ), ∃ l > (0:ℝ), ∃ ε > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) ε,
    ∀ θ ∈ belt, Shape n C l a θ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def VacuumPrice (G : Ground H) : Prop :=
  ∃ ε > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) ε, ∀ z ∈ Loop.patch,
    Slice.arm (Table.net G z) G.vacuum (V left a z) (V top a z) ≤
      ENNReal.ofReal (a^((5:ℝ)/4))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
