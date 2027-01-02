module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Membership
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the two rounding errors before reducing the lower distance. All scale and distance exponents are independent of the comparison depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

open Meet (PositiveScale depth window)
open Real (log)

variable {l : Filter ℕ} {w : ℕ → ℝ}

theorem growth (F : Flow.Frame κ) (hw : PositiveScale l w)
    (hτ : b.unit.val ≤ 1) (hσ : 0 ≤ σ) (B : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ D in atTop, ∀ᶠ s in l,
      let W := window w s
      let j := depth w D s
      let a := (Signal.step F j).val
      exp (σ*W)+9*F.period+3*a ≤ exp (K*W) ∧
      ∀ t : F.Tone, F.size t ≤ B*W → ∀ u : Words t, ∀ ε, Ready ε t j u →
        ∀ n, exp (-K*W)+3*a ≤ scale b u n*exp (-σ*W) := by
  let T := Tree.scope F*B+1
  let K := T+σ+1
  have hp := Real.log_pos F.period_gt
  have h₀ := mul_nonneg (Tree.scope_pos F).le (Nat.cast_nonneg (α := ℝ) B)
  have hK : 1 ≤ K := by unfold K T; linarith only [h₀,hσ]
  refine ⟨K,hK,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (K / log F.period)]
    with D hD
  have ht := Real.tendsto_exp_atTop.comp hw.window_top
  filter_upwards [hw.large,ht.eventually_ge_atTop (4+9*F.period),
    ht.eventually_ge_atTop b.unit.val⁻¹] with s hw₀ hh₁ hh₂
  intro W j a
  have hW : 0 ≤ W := zero_le_one.trans hw₀
  have hE : 4+9*F.period ≤ exp W := hh₁
  have h₁ : exp (-W) ≤ b.unit.val := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) b.unit.property]
    exact hh₂
  have ha : a ≤ exp (-K*W) := by
    change (F.period^j)⁻¹ ≤ _
    rw [show F.period^j = exp ((j:ℝ)*log F.period) by
      rw [Real.exp_natCast_mul,Real.exp_log F.period_pos],← Real.exp_neg,Real.exp_le_exp]
    have he : (D:ℝ)*W ≤ j := Meet.lower_depth w D s
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hD) hW,
      mul_le_mul_of_nonneg_right he hp.le]
  constructor
  · have hR := Real.one_le_exp_iff.mpr (mul_nonneg hσ hW)
    have h₂ : a ≤ 1 := ha.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hK)) hW))
    have h₃ : σ+1 ≤ K := by unfold K T; linarith only [h₀]
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₃ hW))
    rw [add_mul,one_mul,Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le)
    linarith only [hR,h₂,le_mul_of_one_le_left F.period_pos.le hR]
  intro t hsize u ε hu n
  have h₃ := (Magnetic.Word.Geometry.limits t (u.toList.get n)
    (hu.safe.allowed _ (Multiset.mem_toList.mp (List.get_mem ..)))).1
  have h₄ := (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left hsize (Tree.scope_pos F).le))).trans h₃
  have h₅ : exp (-T*W) ≤ scale b u n := by
    rw [show -T*W = -(Tree.scope F*(B*W)) + (-W) by unfold T; ring,Real.exp_add]
    exact (mul_le_mul h₄ h₁ (Real.exp_pos _).le
      (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) (u.toList.get n)).le).trans
      (Short.comparison b.unit hτ F.ratio.property
        (scene t) (u.toList.get n)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le)
  rw [← Real.exp_add,show -T*W + -σ*W = -K*W + W by unfold K; ring,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 4 ≤ exp W by linarith only [hE,F.period_pos]) (Real.exp_pos _).le)
  linarith only [ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
