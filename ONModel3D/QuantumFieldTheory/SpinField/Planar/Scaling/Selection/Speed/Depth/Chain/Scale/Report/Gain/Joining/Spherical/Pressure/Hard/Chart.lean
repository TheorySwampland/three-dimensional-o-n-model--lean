module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For plain words the intrinsic reading has one physical unit power
per occurrence. The common chart can be chosen after fixing the points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

omit [Fintype κ] in
theorem guard (hf : Fit F) : 2 ≤ M.guard := by
  have hh := Mark.Book.bound hf
  have h₁ := le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 2).trans hh) F.period_gt.le
  linarith only [M.spacing,hh,h₁]

private theorem intrinsic (hf : Fit F) (hp : Plain g.word)
    (w : Atlas.Space) (hw : ‖w‖ = 1) (hs : g.Safe F.ratio.val w)
    (hy : Function.Injective g.point) :
    g.value w b p.L p.D F = (∏ i, (g.initialScale i)^p.δ) *
      sphere p.K p.δ (fun i => (g.word.2 i).color) (Atlas.coord w ∘ g.point) := by
  have he (i : Fin g.word.1) : ((g.place w).2 i).center = Atlas.coord w (g.point i) := by
    rw [← hs.chart F.ratio_ge hw i,Atlas.coord_chart]
  have hi : Mark.Interior (g.place w) := by
    refine ⟨g.preserves w hp,fun i j h => hy ?_⟩
    rw [← hs.chart F.ratio_ge hw i,← hs.chart F.ratio_ge hw j]
    exact congrArg (Atlas.chart w) h
  have hc (i : Fin g.word.1) : ((g.place w).2 i).color = (g.word.2 i).color := by
    change (Mixed.item _ _ _).color = _
    cases g.word.2 i <;> rfl
  have ht (i : Fin g.word.1) :
      ((g.place w).2 i).first^p.δ =
        (g.initialScale i)^p.δ * Atlas.unit (Atlas.coord w (g.point i))^(-p.δ) := by
    rw [← he,← g.place_initial w i,Real.mul_rpow (unit_pos _).le (Item.first_pos _).le,
      Real.rpow_neg (unit_pos _).le,mul_comm (Atlas.unit _ ^ p.δ),mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (unit_pos _) _).ne',mul_one]
  rw [g.plain w b p.L p.D hf hi.1]
  change Mark.moment (Grade.law p.K p.δ) (g.place w) = _
  rw [Grade.Raw.law_word p.exchangeable hi,sphere]
  change (∏ i : Fin g.word.1, ((g.place w).2 i).first^p.δ) *
    p.K g.word.1 (fun i => ((g.place w).2 i).color) (fun i => ((g.place w).2 i).center) = _
  simp only [he,hc,ht,prod_mul_distrib,mul_assoc,Function.comp_apply]
  rfl

theorem physical (hf : Fit F) (hp : Plain g.word)
    (hg : g.Protected M.guard F.ratio.val)
    (hs : ∀ i, M.guard*g.finalScale F.ratio.val i ≤ 1)
    (hz : ‖z‖ = 1) (y : Config 2 g.word.1) (hy : Function.Injective y)
    (h : ∀ i, Atlas.chart z (y i) = g.point i) :
    globalAt p M g = (∏ i, (g.initialScale i)^p.δ) *
      sphere p.K p.δ (fun i => (g.word.2 i).color) y := by
  let w := Graph.chosen M.guard F.ratio.val g
  have hw : ‖w‖ = 1 := Graph.chosen_norm ..
  have hd := guard M hf
  have hc : g.Safe F.ratio.val w :=
    (hg.chosen_clear hd F.ratio_ge hs).safe (by linarith only [hd]) F.ratio_ge
  have hi : Function.Injective g.point := by
    intro i j he
    rw [← h i,← h j] at he
    exact hy (Atlas.chart_inj z he)
  have hh (i) : y i ∈ Atlas.openDomain z w := by
    change Atlas.chart z (y i) ≠ -w
    rw [h]
    exact dist_pos.mp ((Graph.final_pos F.ratio_ge i).trans_le (hc i))
  have he : Atlas.coord w ∘ g.point = Atlas.change z w ∘ y := by
    funext i
    rw [Function.comp_apply,← h]
    rfl
  rw [globalAt,intrinsic p hf hp _ hw hc hi,he,
    Mixed.Magnetic.Raw.invariant p.conformal p.continuous _ hz hw hy hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
