module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximation by a dense family of test functions suffices for
projection transport with varying microscopic laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend

open Planar.Recovery
open Recovery.Block.Union.Extend (Match)
open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

/-- The microscopic and limiting observations are on the same coupling.
Each fixed interior bit record is readable on the microscopic side once
the lattice is fine enough. -/
structure Setting (ρ : Measure Ξ) where
  ν : ℕ → ProbabilityMeasure Ω
  μ : FieldLaw 2
  U : Set (Point 2)
  F : ℕ → Ω → Field 2
  π : ℕ → Ξ → Ω
  G : Ξ → Field 2
  m : ℕ → MeasurableSpace Ω
  law : ∀ n, MeasurePreserving (π n) ρ (ν n).toMeasure
  limit : MeasurePreserving G ρ μ.toMeasure
  bounded : ∀ n, m n ≤ inferInstanceAs (MeasurableSpace Ω)
  measured : ∀ n, Measurable (F n)
  tests : ∀ f : SpinTest 2, TendstoInMeasure ρ
    (fun n ξ => F n (π n ξ) f) atTop (fun ξ => G ξ f)
  available : ∀ b, Recovery.Block.Generates U μ b → ∀ j : ℕ,
    ∀ᶠ n in atTop, Measurable[m n] (fun σ => read b j (F n σ))

variable (s : Setting ρ)

def Project (Z : ℕ → Ω → ℝ) (X : Field 2 → ℝ) : Prop :=
  Match ρ (fun n ξ => ((s.ν n).toMeasure[Z n | s.m n]) (s.π n ξ))
    (fun ξ => (s.μ.toMeasure[X | info s.U]) (s.G ξ))

def Remote : Prop :=
  ∀ Y : Field 2 → ℝ, Cylinder (closure s.U)ᶜ Y → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
    Project s (fun n => Y ∘ s.F n) Y

/-- An observation whose own realizations converge before and after
taking the two conditional projections. -/
structure Known (Y : Field 2 → ℝ) : Prop where
  initial : ∀ n, MemLp (Y ∘ s.F n) 2 (s.ν n).toMeasure
  final : MemLp Y 2 s.μ.toMeasure
  direct : Match ρ (fun n ξ => Y (s.F n (s.π n ξ))) (fun ξ => Y (s.G ξ))
  projected : Project s (fun n => Y ∘ s.F n) Y

variable {s} {X Y : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem extend (hX : MemLp X 2 s.μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 (s.ν n).toMeasure)
    (hx : Match ρ (fun n ξ => Z n (s.π n ξ)) (fun ξ => X (s.G ξ)))
    (h : ∀ ε > 0, ∃ Y, Known s Y ∧ (∫ ω, (X ω - Y ω)^2 ∂s.μ.toMeasure) < ε) :
    Project s Z X := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε / 33 := by positivity
  obtain ⟨Y,hY,hxy⟩ := h _ hd
  have ha := hY.direct
  have hp := hY.projected
  unfold Project Match at hp
  unfold Match at hx ha
  filter_upwards [hx.eventually_lt_const hd, ha.eventually_lt_const hd,
    hp.eventually_lt_const hd] with n h₁ h₂ h₃
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (Strong.Extension.compare (s.law n) s.limit (s.m n) (info s.U)
    (hZ n) (hY.initial n) hX hY.final h₁ hxy h₂ h₃).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend
end
