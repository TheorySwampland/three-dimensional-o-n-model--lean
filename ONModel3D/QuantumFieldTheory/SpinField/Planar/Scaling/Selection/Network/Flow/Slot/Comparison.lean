module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Expansion

import Mathlib.Tactic.LinearCombination

/-! Taking one difference identifies the measured and the bilateral solutions up to the leading radial term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open Filter
open scoped Topology

namespace Loop.Expansion

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {l : Loop ι κ} {F : ι → MvPowerSeries ι ℝ} {M : ℕ} {a : (ι → ℝ) → ℝ}
local notation "J" => Separated.Quotient F M
local notation "b" => sample F M a

variable {w : ℤ → κ → Separated.Quotient F M} {p : κ → Separated.Quotient F M}
    {v : ℤ → Separated.Quotient F M} {q : Separated.Quotient F M}
    (h : l.Expansion F M a w p v q) (hr : l.Regular) (ha : AnalyticAt ℝ a 0)

private theorem shift_mul {R : Type} [CommRing R] {u v x y a : R}
    (he : v - a * u = y - a * x) (q : R) (k : ℕ) :
    v - a^(k+1) * q - y = a * (u - a^k * q - x) := by
  rw [pow_succ']
  linear_combination he

include h hr ha

theorem send :
    history (fun j => Grid.form F M (l.edge j)) (difference b w) =
      difference b (Grid.scalar F M (fun z => l.relay z (l.source z))) := by
  obtain ⟨x,hx,he,hz⟩ := h.lift
  have ht := Grid.through F M (analytic_apply hr.operator hx) (delta_analytic ha hr.source)
    (h.transfer hr ha hx he hz) hr.relay
  rw [← he,← Grid.scalar_history F M hr.send hr.edge hx hz,
    ← Grid.scalar_delta F M ha (analytic_apply hr.relay hr.source)]
  refine Eq.trans ?_ (ht.trans ?_)
  · apply Grid.scalar_congr
    filter_upwards [hr.units] with z hu
    exact (relay_operator hu _).symm
  · apply Grid.scalar_congr
    filter_upwards [hr.units,hr.past,hr.send] with z hu hp hs
    exact relay_delta hu hp hs _ _

theorem compare : difference b v = difference b (Grid.scalar F M l.solution) := by
  have hs : Grid.scalar F M l.solution = Grid.scalar F M l.direct +
      Grid.scalar F M (fun z => l.relay z (l.source z)) :=
    Grid.scalar_add F M hr.direct (analytic_apply hr.relay hr.source)
  funext n
  rw [h.edge,h.send hr ha,hs,difference_add]
  rfl

/-- Each nonnegative coefficient splits into the pure leading
term and a coefficient of the analytic solution. -/
theorem split (hg : 1 < a 0) (n : ℕ) :
    v n = b^n * q + Grid.scalar F M l.solution n := by
  let y := Grid.scalar F M l.solution
  have hy : WeakBound (fun k : ℕ => y k) := by
    intro μ
    obtain ⟨A,hA⟩ := Grid.bounded F M hr.solution μ
    exact ⟨A,fun k => hA k⟩
  let d := fun k : ℕ => v k - b^k * q - y k
  have hb : WeakBound d := bound_sub h.scalar hy
  have hs (k) : d (k+1) = b * d k := by
    have he := congrFun (h.compare hr ha) (k:ℤ)
    change v (k+1 : ℤ) - b * v k = y (k+1 : ℤ) - b * y k at he
    dsimp only [d]
    rw [Nat.cast_succ]
    exact shift_mul (R := J) he q k
  have he : v n - b^n * q - y n = 0 := decay_unique F M a hg hb hs n
  rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm] at he
  exact he

end Loop.Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
