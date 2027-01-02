module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Terminal

/-! Retain the single fine measurement at an arbitrary center. The displaced insertion does not require a parent from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Finset Real PowerSeries WordJet Critical Reference Network
open TreeJet (Model Kernel report)
open Layout (Readout level mark point height)
open Restore (positions)
open Restore.Terminal (point_mem)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {A X κ : Type} [Fintype A] [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i : ℕ} {p : Site} {R ρ r : Spacing} {δ : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}

local notation "v" => Layout.level F.ratio r i
local notation "W" => Layout.domain m j
local notation "Y" => TreeJet.Layout.outer m (j^N) (Layout.diameter ρ b.unit v)
local notation "t" => (-(j:ℤ))

open Relay.Positive (Leg divisor)

structure Terminal (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n)
    (Q : Model (↥W → A)) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (k : ℕ) (ε χ D H A₀ : ℝ)
    (g₁ : Readout A ℝ m N j ρ) (f₁ : Readout A Direction m N j ρ) : Prop where
  child : Layout.Leg p b.unit v f₁ g₁ D χ k (Arm.test ε k j)
  child_zero : Layout.Fixed p b.unit v f₁ g₁
  fine : ∀ {y : Point 2} (hy : radius y ≤ 4), y ∈ positions b → ∀ c : Fin 2,
    let hz := h.plan.zone i hi
    let e := hz.foot hy
    let a := Layout.mark p b.unit v y c
    Leg Q (e.sample h.interior) (Expense.pointKernel A ⟨a.1,point_mem e⟩)
      ↑(Y a.1) k 1 (exp (H*j)) (exp (-A₀*j))
      (Exchange.Lift.read lab (divisor lab U s t x a.2.1) c) (f₁ a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
