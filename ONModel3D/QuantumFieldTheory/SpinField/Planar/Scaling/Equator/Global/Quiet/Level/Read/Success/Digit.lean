module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Gain
import Mathlib.Tactic.Linarith

/-! The reference information density of three digit words differs
from the true angular density by a uniform error. The four reference
cell volumes cancel exactly on every occupied cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Filter MeasureTheory Real StatisticalMechanics
open Equator.Prior (flat)
open Equator.Prior.Sheet (gain mark)
open Equator.Prior.Volume
open Equator.Plane (data sample block layer word measurable_word)
open UniqueCFT.Entropy
open scoped Topology

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {σ : Config}

def wiggle (n k : ℕ) : ℝ := 4 * (rate n * width k)

theorem wiggle_limit (n : ℕ) : Tendsto (wiggle n) atTop (𝓝 0) := by
  have h := Equator.Prior.Amplitude.Schmidt.half_limit (4 * (rate n * (2 * Real.pi)))
  refine h.congr fun k => ?_
  rw [wiggle,width,mul_assoc,mul_assoc]

theorem prob_eq (n : ℕ) (p : Register k Z) : prob n p =
    (sample n).toMeasure.real (cell k Z ⁻¹' {p}) := by
  rw [prob,UniqueCFT.Entropy.weight,data,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply measurable_word (measurableSet_cylinder p)]
  rfl

private theorem close_prob (hz : Z ⊆ layer n) (σ : Config) (k : ℕ) :
    Near (rate n * width k) (prob n (cell k Z σ))
      (Equator.Prior.Volume.volume k Z (cell k Z σ) * (cube n).dens (flat Z) σ) := by
  have hs : flat Z ⊆ box n := (Finset.image_subset_image hz).trans
    (show flat (layer n) ⊆ box n from fun _ hx => (mem_layer.mp hx).1)
  let p := cell k Z σ
  have he : prob n p = ∫ τ in cell k Z ⁻¹' {p}, (cube n).dens (flat Z) τ ∂haar :=
    data_real hs (measurableSet_cylinder p) fun _ _ h => slot_congr (i := p) h
  rw [he]
  exact Near.integral (measurable_slot ..) (integrable ((cube n).continuous_dens _) haar).integrableOn
    fun _ h => dens_close (width_nonneg k) (cell_close h)

private def vol (k : ℕ) (A : Finset Sweep.Site) (σ : Config) : ℝ :=
  Equator.Prior.Volume.volume k A (cell k A σ)

private theorem vol_mul (h : Disjoint A B) :
    vol k (A ∪ B) σ = vol k A σ * vol k B σ := by
  rw [vol,← together_cell h,together_volume]
  rfl

private theorem log_prob (hz : Z ⊆ layer n) (h : 0 < vol k Z σ) :
    |log (prob n (cell k Z σ)) - log (vol k Z σ) - mark n (flat Z) σ| ≤ rate n * width k := by
  have hp := mul_pos h ((cube n).dens_pos (flat Z) σ)
  have he : Near (rate n * width k) (prob n (cell k Z σ))
      (vol k Z σ * (cube n).dens (flat Z) σ) := close_prob hz σ k
  obtain ⟨h₁,h₂⟩ := he
  have hq := pos_of_mul_pos_right (hp.trans_le h₂) (exp_pos _).le
  have h₃ := log_le_log hq h₁
  have h₄ := log_le_log hp h₂
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp,log_mul h.ne' ((cube n).dens_pos _ _).ne'] at h₃
  rw [log_mul (exp_pos _).ne' hq.ne',log_exp,log_mul h.ne' ((cube n).dens_pos _ _).ne'] at h₄
  rw [mark]
  exact abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₃]⟩

theorem cell_bound (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B)
    (hz : Z ⊆ layer n) (hl : Disjoint Z A) (hr : Disjoint Z B)
    (hp : 0 < prob n (cell k (Z ∪ A ∪ B) σ)) :
    (rows ha hb hd (port k hz (cell k Z σ) (vacuum n k))).point (cell k A σ) (cell k B σ) ≤
      gain n (flat Z) (flat A) (flat B) σ + wiggle n k := by
  let hza := Finset.union_subset hz ha
  let hzb := Finset.union_subset hz hb
  let hu := Finset.union_subset hza hb
  have ht := Finset.disjoint_union_left.mpr ⟨hr,hd⟩
  have hv : 0 < vol k (Z ∪ A ∪ B) σ := by
    have h := hp.trans_le (close_prob hu σ k).1
    exact pos_of_mul_pos_left (pos_of_mul_pos_right h (exp_pos _).le) ((cube n).dens_pos _ _).le
  have hm := hv
  rw [vol_mul ht] at hm
  have hva := pos_of_mul_pos_left hm (volume_nonneg _)
  have hB := pos_of_mul_pos_right hm (volume_nonneg _)
  have hm' := hva
  rw [vol_mul hl] at hm'
  have hZ := pos_of_mul_pos_left hm' (volume_nonneg _)
  have hvb : 0 < vol k (Z ∪ B) σ := by rw [vol_mul hr]; exact mul_pos hZ hB
  have h₁ := (abs_le.mp (log_prob hu hv)).2
  have h₂ := (abs_le.mp (log_prob hz hZ)).2
  have h₃ := (abs_le.mp (log_prob hza hva)).1
  have h₄ := (abs_le.mp (log_prob hzb hvb)).1
  rw [vol_mul ht,log_mul hva.ne' hB.ne',flat_union,flat_union] at h₁
  rw [vol_mul hr,log_mul hZ.ne' hB.ne',flat_union] at h₄
  rw [flat_union] at h₃
  rw [rows_port ha hb hd hz hl hr,together_cell,together_cell,together_cell,gain,wiggle]
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
