module

public import ONModel3D.StatisticalMechanics.Directional.Restore
public import ONModel3D.StatisticalMechanics.Directional.Restricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison after restoring both complements of the good set,
ising-ii/random.md, lines 93–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {G : Set X}

private theorem transfer_of_averages (hG : MeasurableSet G) {α : ℝ} (ha : α < 1)
    (hp : μ.real Gᶜ ≤ α) (hq : ν.real Gᶜ ≤ α) {f : X → ℝ}
    (hi : Integrable f μ) (hj : Integrable f ν) {d u : ℝ} (hd : 0 ≤ d)
    (hdif : ∀ x y, |f x - f y| ≤ d)
    (hu : 0 < μ.real G → 0 < ν.real G →
      |(∫ x in G, f x ∂μ) / μ.real G - (∫ x in G, f x ∂ν) / ν.real G| ≤ u) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ u + 2*α*d := by
  have hpos (ρ : Measure X) [IsProbabilityMeasure ρ] (h : ρ.real Gᶜ ≤ α) : 0 < ρ.real G := by
    rw [measureReal_compl hG, probReal_univ] at h
    linarith only [h, ha]
  have hμ := hpos μ hp
  have hν := hpos ν hq
  have h₁ := (restore_le μ hG hμ hi hd hdif).trans (mul_le_mul_of_nonneg_right hp hd)
  have h₂ := (restore_le ν hG hν hj hd hdif).trans (mul_le_mul_of_nonneg_right hq hd)
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ ((∫ x in G, f x ∂μ) / μ.real G) _).trans ?_
  refine (add_le_add h₁ ((abs_sub_le _ ((∫ x in G, f x ∂ν) / ν.real G) _).trans
    (add_le_add (hu hμ hν) h₂))).trans_eq ?_
  ring

theorem transfer_le (hG : MeasurableSet G) {α : ℝ} (ha : α < 1)
    (hp : μ.real Gᶜ ≤ α) (hq : ν.real Gᶜ ≤ α) {f : X → ℝ}
    (hi : Integrable f μ) (hj : Integrable f ν) {g d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ g) (hdif : ∀ x y, |f x - f y| ≤ d) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ g + 2*α*d :=
  transfer_of_averages hG ha hp hq hi hj hd hdif fun hμ hν =>
    averages_le μ ν hμ hν hi hj hs

theorem transfer_tanh_le (hG : MeasurableSet G) {α : ℝ} (ha : α < 1)
    (hp : μ.real Gᶜ ≤ α) (hq : ν.real Gᶜ ≤ α) {f : X → ℝ}
    (hi : Integrable f μ) (hj : Integrable f ν) {g d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ g) (hdif : ∀ x y, |f x - f y| ≤ d)
    {r : X → ℝ} (hr : Measurable r) (hf : Measurable f) (hpos : ∀ x ∈ G, 0 < r x)
    (hir : IntegrableOn r G ν) (hif : IntegrableOn (fun x => r x * f x) G ν)
    (hm : μ.real G = ∫ x in G, r x ∂ν)
    (hfm : (∫ x in G, f x ∂μ) = ∫ x in G, r x * f x ∂ν)
    {c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (ht : ∀ x ∈ G, ∀ y ∈ G, r x ≤ Real.exp (4*c) * r y) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ Real.tanh c * g + 2*α*d :=
  transfer_of_averages hG ha hp hq hi hj hd hdif fun hμ hν =>
    restricted_le hG hμ hν hr hf hpos hir hif hm hfm hg hc hs ht

end QFTModel.ONModel3D.StatisticalMechanics.Directional
