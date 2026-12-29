module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.JetCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Payment
import Mathlib.Tactic.Linarith

/-! Select a single real window for all distant tip pairs. After a
small affine adjustment the lower edge estimate is quadratic at zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open MeasureTheory Filter Complex Set Spectral Strip
open Poisson (transform target)
open Tip (shift bend logRate)
open scoped ContDiff Topology ComplexConjugate InnerProductSpace Real

variable {σ : Measure ℝ} {q b C ε : ℝ}

theorem calibration (hq : 0 < q) (hb : 0 < b)
    (h : σ ≤ ENNReal.ofReal C • Spectral.weight q)
    (hm : ∀ s, target q b σ s ≤ target q b σ 0) (he : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ s, |cost q h g 0 s - target q b σ s| ≤ ε/2) ∧
      ∃ R > (0:ℝ), ∀ a d : ℝ, R < a → R < d → ∃ c : ℝ, |c| ≤ ε ∧
        ∀ t : ℝ, cost q h g (bend a d t) (logRate a d t) ≤
          cost q h g 0 0 + c*base t + ε * base t^2 := by
  obtain ⟨η,hη,hpay⟩ := Tip.payment he
  obtain ⟨g,heven,hg,hc,hg'⟩ := Poisson.approx_cost hq hb h (lt_min hη (half_pos he))
  obtain ⟨δ,hδ,hsmall⟩ := Variation.small hq hg hc h hη
  obtain ⟨τ,hτ,hclose⟩ := cost_close hq hg hc h hη
  let d := min (δ/2) τ
  have hd : 0 < d := lt_min (half_pos hδ) hτ
  refine ⟨g,heven,hg,hc,fun s => (hg' s).1.trans (min_le_right _ _),d⁻¹,
    inv_pos.mpr hd,fun a l ha hl => ?_⟩
  have ha' := (inv_pos.mpr hd).trans ha
  have hl' := (inv_pos.mpr hd).trans hl
  have hu := (inv_lt_comm₀ ha' hd).mpr ha
  have hv := (inv_lt_comm₀ hl' hd).mpr hl
  have hu' (t : ℝ) : |bend a l t| < d :=
    (Tip.bottom ha' hl' (Real.exp_pos _)).trans_lt (max_lt hu hv)
  have hw : a⁻¹+l⁻¹ < δ := by
    have : d ≤ δ/2 := min_le_left _ _
    linarith only [hu,hv,this]
  let D := fun s => cost q h g 0 s - target q b σ s
  let F := fun t => cost q h g (bend a l t) (logRate a l t) - cost q h g 0 (logRate a l t)
  have H (t : ℝ) (ht : |t| ≤ 1) :=
    hsmall ((Tip.bend_smooth ha' hl').of_le (by simp))
      ((Tip.logRate_smooth ha' hl').of_le (by simp)) t ((Tip.local_abs ha' hl' _).trans ht)
      (Tip.local_rate ha' hl' _).1 (Tip.local_rate ha' hl' _).2
      ((hu' t).trans_le ((min_le_left _ _).trans (half_le_self hδ.le)))
      ((Tip.local_bend ha' hl' t).1.trans_lt hw) ((Tip.local_bend ha' hl' t).2.trans_lt hw)
  have hg₀ := min_le_left η (ε/2)
  obtain ⟨c,hc₀,hval⟩ := hpay (D := D) (F := F) ha' hl' hm
    (fun s => ⟨(hg' s).1.trans hg₀,(hg' s).2.1.trans hg₀,(hg' s).2.2.1.trans hg₀,
      (hg' s).2.2.2⟩)
    (fun t => hclose _ ((hu' t).trans_le (min_le_right _ _)) _) H
  refine ⟨c,hc₀,fun t => ?_⟩
  have ht := hval t
  dsimp only [D,F] at ht
  rw [Tip.bend_zero ha' hl',Tip.logRate_zero ha' hl'] at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
