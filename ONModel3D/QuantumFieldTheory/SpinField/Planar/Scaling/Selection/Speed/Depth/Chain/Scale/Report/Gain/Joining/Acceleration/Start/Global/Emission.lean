module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Discount
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the local insertion radius to control the ratio of actual prices after replacing a set of centers. The support that stays in place has no multiplicative loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

namespace Background

open Spherical.Atlas
open Network.Volume (unitVolume)
open Set
variable {ι α β χ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype χ]
    {p : ι → Atlas.Space} {a : ι → ℝ}
    {q : α → Atlas.Space} {b : α → ℝ}
    {x : β → Atlas.Space} {c : β → ℝ}
    {v : χ → Atlas.Space} {d : χ → ℝ}
    {D s r : ℝ}

variable {κ : Type} {F : Frame κ} (M : Model F)
    (q : α → Atlas.Space) (b : α → ℝ) (D : ℝ) (a₀ : Wide)
    (g : Graph) (hb : ∀ i, 0 < b i)

omit [Fintype α] in
theorem price_ratio (G : Graph) :
    price M q b D a₀ G / price M q b D a₀ g =
      (M.cost^G.word.1 * M.mark^(count G.word.2)) /
      (M.cost^g.word.1 * M.mark^(count g.word.2)) *
      exp (a₀.val * (extent q b D G F - extent q b D g F)) := by
  rw [price,price,mul_sub,Real.exp_sub]
  exact mul_div_mul_comm ..

include hb

theorem extent_move {x : β → Atlas.Space} {c : β → ℝ} (G : Graph)
    (h : ∀ i, (∃ j, g.point j = G.point i ∧ g.initialScale j ≤ G.initialScale i) ∨
      (∃ j, x j = G.point i ∧ c j ≤ G.initialScale i))
    (i : Fin g.word.1) (hi : g.initialScale i ≤ r)
    (hx : ∀ j, ‖x j‖ = 1) (hn : ∀ j, dist (x j) (g.point i) ≤ r)
    (hs : 0 < s) (hc : ∀ j, s ≤ c j) (hsr : s ≤ r) (hrD : r ≤ D) (hD : D ≤ 1) :
    extent q b D G F - extent q b D g F ≤
      (G.word.1:ℝ) - g.word.1 + count G.word.2 - count g.word.2 +
      gapRate F.ratio.val * (Fintype.card β * (16*unitVolume) * (Real.log (r/s) + 3)) := by
  have ht := move (q := q) g.initial_pos hb G.initial_pos h i hi hx hn hs hc hsr hrD hD
  unfold extent
  linarith only [mul_le_mul_of_nonneg_left ht (gapRate_pos F.ratio.val).le]

theorem price_move {x : β → Atlas.Space} {c : β → ℝ} (G : Graph)
    (h : ∀ i, (∃ j, g.point j = G.point i ∧ g.initialScale j ≤ G.initialScale i) ∨
      (∃ j, x j = G.point i ∧ c j ≤ G.initialScale i))
    (i : Fin g.word.1) (hi : g.initialScale i ≤ r)
    (hx : ∀ j, ‖x j‖ = 1) (hn : ∀ j, dist (x j) (g.point i) ≤ r)
    (hs : 0 < s) (hc : ∀ j, s ≤ c j) (hsr : s ≤ r) (hrD : r ≤ D) (hD : D ≤ 1) :
    price M q b D a₀ G / price M q b D a₀ g ≤
      (M.cost^G.word.1 * M.mark^(count G.word.2)) /
      (M.cost^g.word.1 * M.mark^(count g.word.2)) *
      exp (a₀.val * ((G.word.1:ℝ) - g.word.1 + count G.word.2 - count g.word.2 +
        gapRate F.ratio.val * (Fintype.card β * (16*unitVolume) * (Real.log (r/s) + 3)))) := by
  rw [price_ratio]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (extent_move q b D g hb G h i hi hx hn hs hc hsr hrD hD) a₀.nonneg)) ?_
  exact (div_pos (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _))
    (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _))).le

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
