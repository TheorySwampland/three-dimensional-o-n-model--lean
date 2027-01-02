module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Marginal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The background price charges no occupied volume twice. Its comparison with the full price has an explicit constant depending only on the retained centers. -/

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

def extent (F : Frame κ) := 1 + (g.word.1:ℝ) + count g.word.2 +
  gapRate F.ratio.val * extra g.point g.initialScale q b D

def price := M.cost^g.word.1 * M.mark^(count g.word.2) * exp (a₀.val * extent q b D g F)

omit [Fintype α] in
theorem price_pos : 0 < price M q b D a₀ g :=
  mul_pos (mul_pos (pow_pos M.cost_pos _) (pow_pos M.mark_pos _)) (Real.exp_pos _)

include hb

theorem extent_nonneg : 0 ≤ extent q b D g F := by
  unfold extent
  exact add_nonneg (add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (mul_nonneg (gapRate_pos _).le (extra_nonneg g.initial_pos hb _))

theorem extent_le : extent q b D g F ≤ Surface.size F D g := by
  unfold extent Surface.size Model.extent Graph.gap
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (extra_le g.initial_pos hb _)
    (gapRate_pos _).le)

theorem price_le : price M q b D a₀ g ≤ Surface.price M D a₀ g :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (extent_le q b D g hb) a₀.nonneg))
    (mul_nonneg (pow_nonneg M.cost_pos.le _) (pow_nonneg M.mark_pos.le _))

theorem full_le :
    Surface.price M D a₀ g ≤ exp (a₀.val * gapRate F.ratio.val * Gap.total q b D) *
      price M q b D a₀ g := by
  have h := mul_le_mul_of_nonneg_left (loss g.initial_pos hb D (p := g.point) (q := q))
    (mul_nonneg a₀.nonneg (gapRate_pos F.ratio.val).le)
  rw [Surface.price,price,mul_left_comm (exp _) _ (exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (pow_nonneg M.cost_pos.le _) (pow_nonneg M.mark_pos.le _))
  unfold extent Surface.size Model.extent Graph.gap
  linarith only [h]

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
