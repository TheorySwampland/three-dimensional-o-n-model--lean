module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Nesting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference

/-! The two terminal measurements are signed readings of the same
ring. The parent uses its own inverse root and its own one-step sample.
Each transfer keeps its exterior estimate on the entire arm cylinder. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset Real PowerSeries WordJet Critical Reference Network
open TreeJet (Model Kernel report)
open Layout (Readout level mark point height)
open Restore (positions)
open Restore.Terminal (parent point_mem parent_mem reserve parent_dist)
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

structure Terminal (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n)
    (hp : ‖p‖ ≤ width m) (Q : Model (↥W → A)) (lab : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (k P : ℕ) (ε χ D H A₀ σ : ℝ)
    (g₁ g₀ : Readout A ℝ m N j ρ) (f₁ f₀ : Readout A Direction m N j ρ) : Prop where
  child : Layout.Leg p b.unit v f₁ g₁ D χ k (Arm.test ε k j)
  raised : Layout.Leg p b.unit v f₀ g₀ D χ k (Arm.test ε k j)
  child_zero : Layout.Fixed p b.unit v f₁ g₁
  raised_zero : Layout.Fixed p b.unit v f₀ g₀
  fine : ∀ {y : Point 2} (hy : radius y ≤ 4), y ∈ positions b → ∀ c : Fin 2,
    let hz := h.plan.zone i hi
    let e := hz.foot hy
    let a := Layout.mark p b.unit v y c
    Leg Q (e.sample h.interior) (Expense.pointKernel A ⟨a.1,point_mem e⟩)
      ↑(Y a.1) k 1 (exp (H*j)) (exp (-A₀*j))
      (Exchange.Lift.read lab (divisor lab U s t x a.2.1) c) (f₁ a)
  coarse : ∀ {y : Point 2} (hy : radius y ≤ 4), y ∈ positions b → ∀ c : Fin 2,
    let hz := h.plan.zone i hi
    let e := hz.foot hy
    let a := Layout.mark p b.unit v y c
    let z := Layout.point 0 (parent m v) y
    Leg Q (e.sample h.interior) (TreeJet.Entry.sample K (0,{z})
      (parent_mem e h.interior (reserve hz) (parent_dist hp v y)))
      ↑(Y a.1) k 1 (exp (H*j)) (exp (-A₀*j))
      (Exchange.Lift.at_site z (Exchange.Lift.read lab
        (divisor lab U s (t+1) x (Layout.height b.unit (parent m v))) c)) (f₀ a)
  moment : Scale m j v → ∀ {y : Point 2} (hy : radius y ≤ 4), y ∈ positions b → ∀ c : Fin 2,
    let T := ((h.plan.zone i hi).foot hy).sample h.interior
    let a := Layout.mark p b.unit v y c
    (∑ o, Q.charge T o * testNorm k 1 (f₁ a o - f₀ a o)^(P+1)) ≤ exp (-σ*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
