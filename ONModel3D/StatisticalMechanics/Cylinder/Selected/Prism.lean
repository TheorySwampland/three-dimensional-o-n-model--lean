module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Bias.Removal
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Standard
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! An orienting field vanishing per site but diverging in total
selects the pole along all even widths of the physical cylinder. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory PhaseDiagram
open Shape (widths)
open scoped Topology

variable {N : ℕ+} {β ρ δ ε : ℝ}

theorem prism (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (M : ℕ) [NeZero M] {h : ℕ+ → ℝ} (hp : ∀ᶠ L in widths, 0 ≤ h L)
    (hh : Tendsto h widths (𝓝 0))
    (hV : Tendsto (fun L => h L * Fintype.card (Periodic.T (M*L.val) L)) widths atTop)
    (hε : 0 < ε) :
    Tendsto (fun L => (Bias.tilt N L β M (h L)).real
      {σ | ε ≤ ‖torusMean σ - spontaneousMagnetization N β • (Direction.north N).val‖})
      widths (𝓝 0) := by
  obtain ⟨C,c,h₀,_,hc,hh₀,hv⟩ := vector hN hβ hm M hε
  have ht := (Real.tendsto_exp_atBot.comp
    (hV.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [Shape.even,hv.filter_mono Shape.widths_le,hp,hh.eventually_le_const hh₀]
    with L hL hs hL' h₁
  let a : ℕ+ := ⟨M * L.val,Nat.mul_pos (NeZero.pos M) L.pos⟩
  have h₂ := Nat.le_mul_of_pos_left L.val (NeZero.pos M)
  have ha : Size M L a L L := ⟨hL.mul_left M,hL,hL,h₂,le_rfl,le_rfl,le_rfl,h₂,h₂⟩
  exact hs a L L ha _ hL' h₁

theorem converges (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (M : ℕ) [NeZero M] (hδ : 0 < δ) (hd : δ < 1) (hε : 0 < ε) :
    Tendsto (fun L => (Bias.tilt N L β M
      (Shape.field L ρ (spontaneousMagnetization N β) (Excess.lower δ L))).real
      {σ | ε ≤ ‖torusMean σ - spontaneousMagnetization N β • (Direction.north N).val‖})
      widths (𝓝 0) := by
  refine prism hN hβ hm M (.of_forall fun L =>
    (Shape.field_pos L hρ hm (Excess.lower_pos δ L)).le) ?_ ?_ hε
  · exact ((Excess.lower_small hδ).const_mul ρ).div_atTop
      (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp Skew.width_limit).const_mul_atTop hm)
  · refine ((Shape.Span.standard hδ hd).large.const_mul_atTop
      (Shape.drive_pos hρ hm M)).congr fun L => ?_
    rw [Shape.field_eq,mul_right_comm _ (Excess.lower δ L),Shape.scale_card,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
