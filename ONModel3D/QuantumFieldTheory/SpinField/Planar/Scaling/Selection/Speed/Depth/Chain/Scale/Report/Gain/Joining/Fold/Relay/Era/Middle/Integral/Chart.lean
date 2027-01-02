module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The recorded unit and translated center stay in one linear window of signed labels, uniformly in the measurement depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Real
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {u : Contact.Words t} {j : ℕ} {ε K W B r δ : ℝ} {v : ℤ}

def markPrice (F : Flow.Frame κ) (K : ℝ) := max (K+1) (K/log F.period)

theorem price_one (F : Flow.Frame κ) (hK : 0 ≤ K) : 1 ≤ markPrice F K :=
  (le_add_of_nonneg_left hK).trans (le_max_left ..)

theorem scale_range (hK : 0 ≤ K) (hW : 1 ≤ W)
    (ht : (F.tone v).val = r) (h₀ : exp (-K*W) ≤ r) (h₁ : r ≤ F.period) :
    |(v:ℝ)| ≤ markPrice F K * W := by
  have hp := Real.log_pos F.period_gt
  have ht₀ : exp ((v:ℝ)*log F.period) = r := (Tile.period_eq F v).symm.trans ht
  have hv := Real.exp_le_exp.mp (h₀.trans_eq ht₀.symm)
  have hu : (v:ℝ) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hp
    rw [one_mul,← Real.exp_le_exp,ht₀,Real.exp_log F.period_pos]
    exact h₁
  have hb : -(v:ℝ) ≤ markPrice F K * W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hW))
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [hv]
  exact abs_le.mpr ⟨by linarith only [hb],hu.trans
    (one_le_mul_of_one_le_of_one_le (price_one F hK) hW)⟩

local notation "p₀" => Contact.marks b t j u
local notation "a₀" => Subtype.val (Signal.step F j)

theorem mark_range (hτ : ∃ v : ℤ, b.unit.val = F.period^v)
    (hshort : b.unit.val ≤ 1) (hu : Ready ε t j u) (i : Index p₀)
    (hK : 0 ≤ K) (hW : 1 ≤ W) (hδ : δ ≤ 1)
    (h : exp (-K*W)+3*a₀ ≤ Tile.scale b u (Target.numbering b j u i)*δ) :
    |(F.octave (Tile.scale b u (Target.numbering b j u i)):ℝ)| ≤ markPrice F K*W := by
  have ht := (side_unit hτ hu i).1
  exact scale_range hK hW ht ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (Signal.step F j).property.le)).trans
    (h.trans (mul_le_of_le_one_right (Tile.scale_pos b u _).le hδ))) (Tile.scale_le hshort hu _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
