module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Scalar
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Dual
import Mathlib.Tactic

/-! The optimal plan yields the required global field at each interior time.
No simultaneous measurable choice of these extensions is needed. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open MeasureTheory Set Linear Coordinate Transport
open Passage (Ready)
open Heat (truncated)

variable {V E κ R : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ] [Fintype R]
  {u v : E → V} {J s₀ : E → ℝ} {d : V → ℝ} {D t b h Y s q : ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {g : (V → ℝ) → V → ℝ}
  {L : Matrix (Option κ) (Option κ) ℝ}

theorem gradient (p : Ready u v J s₀ d D t b h Y π) (hs : s ∈ Ioo 0 1) :
    ∃ g, Gradient π (truncated h) s (2 * h) g := by
  have hp := Split.plus_weight u v p.net.strength s₀ d
  have hq := Split.minus_weight u v p.net.strength s₀ d
  have := hp.prob p.box
  have hc := Heat.regular_truncated p.cut
  have hμ := (hp.hasDensity p.box).ae_mem measurableSet_Icc
  have hν := (hq.hasDensity p.box).ae_mem measurableSet_Icc
  obtain ⟨φ, ψ, hdual⟩ := exists_dual isCompact_Icc hμ hν
    (hc.toSmooth.lipschitzOnWith_cost isCompact_Icc) p.opt
  have hK := p.opt.toIsPlan.support_subset (hp.hasDensity p.box) (hq.hasDensity p.box) isClosed_Icc
  exact exists_gradient hμ.exists hK hc.toSmooth hc.curvature hc.bound hs hdual

theorem field_bound (p : Ready u v J s₀ d D t b h Y π) (hs : s ∈ Ioo 0 1)
    (hg : Gradient π (truncated h) s (2 * h) g) :
    FieldBound (Coordinate.field b d g) s (8 * bound) :=
  hg.field_bound (p.cut.trans_le p.width) p.box.pos hs (by linarith [p.cut])
    (by linarith [p.width])

theorem move_cap (p : Ready u v J s₀ d D t b h Y π)
    (hg : Gradient π (truncated h) s (2 * h) g)
    (hL : Dissipative L q) (hq : 1 ≤ q)
    (hκ : Fintype.card (Option κ) ≤ 3 * Fintype.card R)
    (hsize : h / b * Real.sqrt (Fintype.card R : ℝ) ≤ 1 / 4)
    (z : Option κ × V → ℝ) (a : Option κ) (i : V) :
    |displacement L s (Coordinate.field b d g) z (a, i)| ≤ b := by
  have hb := p.cut.trans_le p.width
  refine (abs_displacement_le_cap hL hq hg hb p.box.pos p.cut.le hκ z a i).trans ?_
  exact (cap_le hb hsize).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
