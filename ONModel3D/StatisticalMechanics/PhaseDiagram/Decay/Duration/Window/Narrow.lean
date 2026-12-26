module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Double
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Band

/-! The sum of the second moments of the disjoint bands tends to zero with their
relative width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

theorem narrow_sum (a : Fin 3) (W : ℕ) (X : Finset Site) (F : Site → Site → ℝ) :
    (∑ t ∈ X.image (band a W), ∑ x ∈ X, ∑ y ∈ X,
      narrow a W t x * narrow a W t y * F x y) =
    ∑ x ∈ X, ∑ y ∈ X with band a W y = band a W x, F x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_eq_single_of_mem (band a W x) (mem_image_of_mem _ hx), sum_filter]
  · exact sum_congr rfl fun y _ => by simp [narrow]
  · exact fun t _ ht => sum_eq_zero fun _ _ => by simp [narrow, ht.symm]

theorem narrow_small (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hF : Chain.IsFree i j ν)
    (L : ℕ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∃ W : ℕ, 0 < W ∧ κ * R ≤ W ∧
      ∀ (a : Fin 3) (f : Fin N → ℝ), (∑ t ∈ univ.erase i, f t ^ 2 = 1) →
      ∑ t ∈ (box (L * R)).image (band a W),
        ∫ σ, ‖doubleWindow i j ν L R f (narrow a W t) σ‖ ^ 2 ∂ν.toMeasure ≤ ε := by
  obtain ⟨C, hc, hC⟩ := doublePair_le h hij hF L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let δ := ε / (27 * L ^ 3 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η, hη, hnear⟩ := loss_small L hL hδ
  obtain ⟨κ, hk, hband⟩ := band_small L hη
  refine ⟨κ, hk, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC, hnear, hband] with R hR hp hn hb
  obtain ⟨W, hW, hW', hB⟩ := hb
  refine ⟨W, hW, hW', fun a f hf => ?_⟩
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  simp only [doubleWindow_square h hij]
  rw [narrow_sum]
  refine (sum_le_card_nsmul _ _ (C * (δ * R ^ 3) / (R : ℝ) ^ 6) fun x hx => ?_).trans ?_
  · rw [← sum_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left
      (hn _ (hB a (band a W x)) x) hc.le)) (by positivity)
    rw [mul_sum]
    exact sum_le_sum fun y hy => hp f hf x hx y (mem_filter.mp hy).1
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Tensor.card_box_le hL hR) (by positivity)).trans_eq ?_
    unfold δ
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
