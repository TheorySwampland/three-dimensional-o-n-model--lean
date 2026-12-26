module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drop
import Mathlib.Tactic

/-! The contribution of order one from the lower endpoint cancels the transverse Ward term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}

def center (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  t * (velocity N L β ρ m r t - drive ρ m r * L.val * m) + d N

theorem Estimate.center_limit (he : Estimate N β ρ m r a b) (hs : Span a b)
    (hi : Anchor N β ρ m r a b) :
    Tendsto (fun L => center N L β ρ m r (a L)) widths (𝓝 0) := by
  have h := ((he.drop hs).add (Tendsto.const_mul (drive ρ m r) hi)).add_const (d N)
  rw [mul_zero, add_zero, neg_add_cancel] at h
  refine h.congr fun L => ?_
  rw [center, velocity_eq N L β ρ m r (b L)]
  ring

theorem center_identity {q x t y v w m d : ℝ} (hq : 0 < q) (hx : 0 < x) (ht : 0 < t)
    (he : (q*x)^2 * y = v^2 + w + 2*d*(v/t)) :
    x*t*(y - m^2) = ((t*(v-q*x*m)+d)^2/(x*t) + 2*q*m*(t*(v-q*x*m)+d) +
      t^2*w/(x*t) - d^2/(x*t)) / q^2 := by
  field_simp at he ⊢
  linear_combination t * he

theorem Estimate.low_limit (he : Estimate N β ρ m r a b) (hs : Span a b) :
    Tendsto (fun L => a L ^ 2 * longitudinal N L β ρ m r (a L) / (L.val * a L)) widths (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := he.low_bounded hs
  have h := (tendsto_const_nhds (x := K)).div_atTop hs.large
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hs.positive] with L hL
    have := hL.1
    have hv := variance_nonneg (total 0) (ensemble N L β ρ m r (a L))
    unfold longitudinal
    positivity
  filter_upwards [hs.positive,hK] with L hL hL'
  exact div_le_div_of_nonneg_right hL' (mul_nonneg (Nat.cast_nonneg _) hL.1.le)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
