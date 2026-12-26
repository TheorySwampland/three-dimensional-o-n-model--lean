module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Difference
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Layer
import Mathlib.Tactic

/-! Finite-volume concentration controls the vacuum radius and hence the ordinary heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law)

variable {μ ε : ℝ}

theorem layer_decay (N : ℕ+) (hβ : 0 < β) (he : 0 < ε) :
    Tendsto (fun L : ℕ+ => (L.val : ℝ)^d N *
      (Periodic.law N L β (2 * L.val)).real {σ |
        ε ≤ ‖layerMean (Periodic.slice 0 σ) - PhaseDiagram.torusMean σ‖}) widths (𝓝 0) := by
  have hn := width_pos N
  have hb : 0 < β * ε^2 / (12 * (N.val : ℝ)^2) := by positivity
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg) ?_ (damped N (2*N.val) hb)
  filter_upwards [even] with L hL
  have hl := width_pos L
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (Concentration.whole L N hβ (hL.mul_left 2) hL 0 he.le).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  congr 2
  field_simp
  ring

theorem Typical.radius (h : Typical N β μ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hp : Pressure N β ρ p c) :
    Tendsto (fun L => ∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β) widths (𝓝 0) :=
  hp.radius_of_slice hβ.le hρ fun _ he => h.slice he (layer_decay N hβ (half_pos he))

theorem Typical.asymptotic (h : Typical N β μ) (hβ : 0 < β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hp : Pressure N β ρ p c) : Asymptotic N β ρ :=
  (result hβ hρ hp (Ordered.of_radius hβ hμ (h.radius hβ hρ hp))).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
