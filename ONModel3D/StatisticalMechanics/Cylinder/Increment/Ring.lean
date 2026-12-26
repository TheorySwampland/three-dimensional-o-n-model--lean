module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Weight
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Contract

/-! Rewriting the periodic spin integral in the vacuum marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {m n : ℕ}

open PhaseDiagram FixedCenter.Large

theorem integral_layers_real [NeZero n] (F : (ZMod n → Layer N L) → ℝ) :
    (∫ σ, F (Periodic.layers σ) ∂spinProduct N (Periodic.T n L)) =
      ∫ s, F s ∂Measure.pi fun _ : ZMod n => Vacuum.law N L := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact Periodic.integral_layers (fun s => F s)

theorem ring_integral (β : ℝ) (F : (Fin (n+1) → Layer N L) → ℝ) :
    (∫ σ, F (Periodic.layers σ) * torusWeight β (prismMap (n+1) L.val) σ
      ∂spinProduct N (Periodic.T (n+1) L)) =
    Vacuum.lead N L β ^ (n+1) * bridge β n 1 F := by
  simp only [Periodic.weight]
  refine (integral_layers_real (n := n+1) (fun s => F s *
    (∏ i, kernel β (s i) (s (i+1))))).trans ?_
  unfold bridge path
  rw [integral_product, ← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun s => ?_
  refine (congrArg (fun a => F s * a) (ring_weight β (n := n) s)).trans ?_
  dsimp only
  ring

theorem periodic_ring (hβ : 0 ≤ β) (hn : 0 < n) (F : (Fin (n+1) → Layer N L) → ℝ) :
    (∫ σ, F (Periodic.layers σ) ∂Periodic.law N L β (n+1)) =
      bridge β n 1 F / Spectral.theta N L β (Vacuum.lead N L β) (n+1) := by
  rw [Periodic.law,integral_torusLaw,ring_integral,
    ← Periodic.partition N L hβ (by omega : 2 ≤ n+1), Spectral.theta, div_div_eq_mul_div]
  rw [mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
