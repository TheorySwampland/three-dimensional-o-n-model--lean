module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Point
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Definition

/-! A finite-volume sign covariance estimate. The cost of the exceptional
global direction remains explicit, so the separation may be truncated
before applying the estimate on a logarithmic total-field interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open Stiffness.Mark (along vectors)
open Direction (north)
open Real (exp)
open scoped InnerProductSpace

def Estimate (N : ℕ+) (β : ℝ) (P r : ℕ) (c C δ : ℝ) : Prop :=
  ∀ {L a b d : ℕ+}, Selected.Size P L a b d →
    ∀ {R k : ℕ} {A : Finset (Finset Site)}, Family r R k A → 3*R ≤ L.val →
    Set.InjOn (High.box a b d) (box (3*R) : Set Site) →
    ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 →
    ∀ v : Spin N, (1:ℝ)/2 ≤ ⟪v.val,(north N).val⟫_ℝ →
    ∀ x y : High.Torus a b d, Far x y (High.box a b d) R →
      (∫ σ, Displacement.covariance (High.J β (High.box a b d))
        (along v.val (fun _ => h • (north N).val))
        (fun i => |along v.val (vectors σ) i|) x y ∂Ghost.law N β (High.box a b d) h) ≤
      C * exp (-c * k) + exp (C * k) *
        (Ghost.law N β (High.box a b d) h).real
          {σ | δ ≤ ‖torusMean σ - spontaneousMagnetization N β • (north N).val‖}

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
