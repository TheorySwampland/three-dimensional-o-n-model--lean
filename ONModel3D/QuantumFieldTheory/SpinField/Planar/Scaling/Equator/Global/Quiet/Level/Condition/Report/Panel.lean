module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Report.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Report.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both the mean and a higher moment of the positive information
density are controlled for the same report. The larger radius unit
is used for design and the smaller one for the moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Report

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Equator.Prior.Sheet
open Equator.Window.Ramp
open Equator.Window.Ramp.Shell (Origin)
open Equator.Window.Ramp.Budget.Centered (increment)

variable {ν μ : Channel.State} {X p B t Q : ℝ} {U J P S : Finset Site}

/-- A report after which the positive information density of the wall
has a small mean and a bounded moment of order above one. -/
structure Forecast (μ : Channel.State) (X : ℝ) (U J P S : Finset Site) (Y : Panel)
    (p B t : ℝ) : Prop where
  small : (∫ z, max (increment μ X U J P S Y z) 0 ∂White.law μ X) ≤ 3 / t^2
  finite : Integrable (fun z => max (increment μ X U J P S Y z) 0 ^ p) (White.law μ X)
  bound : (∫ z, max (increment μ X U J P S Y z) 0 ^ p ∂White.law μ X) ≤ B

private theorem positive_limit (ht : 1 ≤ t) :
    0 < 1/t^4 ∧ 1/t^4 ≤ 1 ∧ 3 * Real.sqrt (1/t^4) = 3 / t^2 := by
  have h := zero_lt_one.trans_le ht
  refine ⟨by positivity,one_div_le_one_div_of_le one_pos (one_le_pow₀ ht) |>.trans_eq (one_div_one),?_⟩
  rw [Real.sqrt_div zero_le_one,Real.sqrt_one,show t^4 = (t^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _),mul_one_div]

private theorem inside_half {c : Site} {R : ℕ}
    (h : P ⊆ move c (box R)) : P ⊆ window c R := h.trans (cube_mono (by omega))

theorem forecasts (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 ≤ Q) :
    ∃ (l : ℕ) (p B : ℝ), 1 < p ∧ 0 ≤ B ∧
      ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop, ∀ {c : Site} {Λ J P S : Finset Site}
        (σ : SpinConfiguration 2), move c (box (40*R)) ⊆ Λ →
        J ⊆ window c R → Thin J Q → P ⊆ move c (box R) → Disjoint P J →
        S ⊆ window c R → Disjoint S (move c (box (4*R))) →
        ∃ Y : Panel, Y.Fits (move c (box (4*R))) (t^l) ∧
          Forecast (volumeLaw betaChi Λ 0 σ) (boxSum ν (2*R)) (window c R) J P S Y p B t := by
  obtain ⟨o,_⟩ := Origin.choose hν zero_lt_one 1 2
  obtain ⟨l,hl⟩ := trial o Q hQ
  obtain ⟨C,hC,h⟩ := chance o Q hQ
  have hδ := order_pos o
  have hδ' := order_le o
  have h₁ : 0 ≤ C+2+2 := by positivity
  refine ⟨l,1+order o,powerCost (C+2+2) (order o),by linarith,
    powerCost_nonneg h₁ hδ (by linarith),?_⟩
  have hr : Tendsto (fun R : ℕ => 2*R) atTop atTop :=
    tendsto_atTop_mono (fun _ => by dsimp; omega) tendsto_id
  filter_upwards [hl,eventually_ge_atTop (1:ℝ)] with t htrial ht
  filter_upwards [hr.eventually htrial,eventually_gt_atTop 0] with R hR hR'
  intro c Λ J P S σ hΛ hJ hthin hP hd hS hs
  have hs' : Disjoint S (move c (box (2*(2*R)))) := by
    rw [show 2*(2*R) = 4*R by omega]
    exact hs
  have huv : window c R ⊆ window c (2*R) := cube_mono (by omega)
  obtain ⟨Y,hY,hy⟩ := hR σ ((cube_mono (by omega)).trans hΛ) (hJ.trans huv)
    hthin (hP.trans (cube_mono (by omega))) (hS.trans huv) hs'
  rw [show 2*(2*R) = 4*R by omega] at hY
  have hy₄ := hY.1.trans sdiff_subset
  have hyU : Y.support ⊆ window c R := hy₄.trans (cube_mono (by omega))
  have hP' := inside_half hP
  have hP₂ := hP.trans (cube_mono (by omega : R ≤ 2*R))
  have hY₂ : Disjoint Y.support (move c (box (2*R))) := sdiff_disjoint.mono_left hY.1
  have hS₂ := hs.mono_right (cube_mono (by omega : 2*R ≤ 4*R))
  have hΛ' : move c (box (20*R)) ⊆ Λ := (cube_mono (by omega)).trans hΛ
  have hμ := ((window_region hR' hΛ' σ) _ (Subset.refl _)).window
  have h₀ := h σ hR' hΛ' hJ hthin hP (union_subset hS hyU) (disjoint_union_left.mpr
    ⟨hS₂,hY₂⟩) hd
  have hf := panel_tame (Z := boxSum ν (2*R)) hμ hJ hP' hS hyU
    (hY₂.mono_right hP₂).symm hδ (by linarith) h₀
  obtain ⟨hf₁,hf₂⟩ := panel_moment hf h₁ hδ (by linarith)
  refine ⟨Y,⟨hy₄,hY.2⟩,?_,hf₁,hf₂⟩
  obtain ⟨ht₁,ht₂,ht₃⟩ := positive_limit ht
  rw [← ht₃]
  refine (positive hμ hJ hP' hS hyU (hS₂.mono_right hP₂).symm ht₁ ht₂ ?_).2
  rw [Shell.cmi_eq _ _ (by rwa [sites_truth] : sites (truth P) ⊆ window c R)
    (by rw [sites_union,sites_truth,sites_read]; exact union_subset hJ hyU) (by rwa [sites_truth])]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Report
end
