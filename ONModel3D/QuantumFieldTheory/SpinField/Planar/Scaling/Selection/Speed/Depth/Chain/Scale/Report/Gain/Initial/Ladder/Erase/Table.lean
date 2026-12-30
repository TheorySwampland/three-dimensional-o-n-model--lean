module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Moment
import Mathlib.Tactic.Ring

/-! Estimate the norm of the error in all projection rows,
including a mismatch in the overall magnetic multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase

open MeasureTheory StatisticalMechanics NonGaussian Finset
open Stress.Fixed.Construction
open Recovery.Layer.Match.Stair (Region)
open Recovery.Letter
open Piece (Row Vector read continuous_read cell coefficient)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν π : ProbabilityMeasure Ω} {L : ℕ} {i : Site}
    (e : Tag.Gain) (d : Site → I) (q r : ℕ)

def missing (ν : ProbabilityMeasure Ω) (L : ℕ) (i : Site) (a : I → Bool) (σ : Ω) :
    Vector q r := fun k =>
  Signal.field (cell 0 L i k.1)
    (deleted d (fun _ => coefficient ν L (cell 0 L i k.1)) a) k.2 σ

omit [Fintype I] [DecidableEq I] in
theorem continuous_missing (ν : ProbabilityMeasure Ω) (L : ℕ) (i : Site) (a : I → Bool) :
    Continuous (missing d q r ν L i a) :=
  continuous_pi fun _ => Signal.continuous_field ..

theorem missing_mean (hν : IsFreeBoundaryState betaChi ν) (hπ : Region π 0 L i) :
    (coins e I).mean (fun a => ∫ σ, ‖missing d q r ν L i a σ‖ ∂π.toMeasure) ≤
      Fintype.card (Row q r × Fin 2) * Real.sqrt e.val := by
  let Y := missing d q r ν L i
  refine ((coins e I).mean_mono (g := fun a => ∑ k, ∫ σ, |Y a σ k| ∂π.toMeasure)
    (fun a => ?_)).trans ?_
  · have hc : Continuous (Y a) := continuous_missing ..
    have hi (k : Row q r × Fin 2) (_ : k ∈ univ) :
        Integrable (fun σ => |Y a σ k|) π.toMeasure :=
      ((continuous_apply k).comp hc).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_finsetSum _ hi]
    refine integral_mono (hc.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_finsetSum _ hi) fun σ => ?_
    simpa only [sub_zero,Pi.zero_apply,zero_sub,abs_neg] using
      Recovery.Layer.Match.Draw.norm_sub_le_sum (0 : Vector q r) (Y a σ)
  rw [Law.mean_sum _ _ (fun k a => ∫ σ, |Y a σ k| ∂π.toMeasure)]
  refine (sum_le_card_nsmul _ _ (Real.sqrt e.val) fun k _ => ?_).trans_eq ?_
  · have hs : cell 0 L i k.1 ⊆ Mesh.Root.Block.tile 0 L i := Piece.subset_tile
    exact mean e d _ hν (hπ.inside.mono hs) (Piece.variance_le hν hs) k.2
  rw [card_univ,nsmul_eq_mul]

def partialRead (ν : ProbabilityMeasure Ω) (L : ℕ) (i : Site) (z : ℝ) (a : I → Bool)
    (σ : Ω) : Vector q r :=
  z • (read ν 0 L q r i σ - missing d q r ν L i a σ)

theorem partial_cost (hν : IsFreeBoundaryState betaChi ν) (hπ : Region π 0 L i)
    {z ξ : ℝ} (hz : |z-1| ≤ ξ) (hz' : |z| ≤ 2) :
    (coins e I).mean (fun a => ∫ σ,
      ‖partialRead d q r ν L i z a σ - read ν 0 L q r i σ‖ ∂π.toMeasure) ≤
      (ξ + 2 * Real.sqrt e.val) * Fintype.card (Row q r × Fin 2) := by
  let Y := missing d q r ν L i
  let X := read ν 0 L q r i
  have hx : Continuous X := continuous_read ..
  have hξ := (abs_nonneg _).trans hz
  refine ((coins e I).mean_mono (g := fun a =>
    ξ * (∫ σ, ‖X σ‖ ∂π.toMeasure) + 2 * ∫ σ, ‖Y a σ‖ ∂π.toMeasure) (fun a => ?_)).trans ?_
  · have hy : Continuous (Y a) := continuous_missing ..
    have hi := (hx.norm.integrable_of_hasCompactSupport (μ := π.toMeasure) (.of_compactSpace _)).const_mul ξ
    have hj := (hy.norm.integrable_of_hasCompactSupport (μ := π.toMeasure) (.of_compactSpace _)).const_mul 2
    rw [← integral_const_mul,← integral_const_mul,← integral_add' hi hj]
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (hi.add hj) (.of_forall fun σ => ?_)
    have he : partialRead d q r ν L i z a σ - X σ = (z-1) • X σ - z • Y a σ := by
      unfold partialRead X Y
      rw [smul_sub,sub_smul,one_smul,sub_right_comm]
    change ‖partialRead d q r ν L i z a σ - X σ‖ ≤ ξ * ‖X σ‖ + 2 * ‖Y a σ‖
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hz' (norm_nonneg _))
  rw [Law.mean_add,Law.mean_const,Law.mean_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Draw.read_moment hν hπ q r) hξ)
    (mul_le_mul_of_nonneg_left (missing_mean e d q r hν hπ) zero_le_two)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase
end
