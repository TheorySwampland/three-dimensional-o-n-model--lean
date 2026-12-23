module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Blend

/-! The three chains that end in a cell, summed over the grid. As the cells shrink each sum converges to the chain at the centre of the clock window, uniformly in the position of the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State State.Arrival
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {ζ Q : Space → ℝ} {C δ ρ τ : ℝ}

theorem profile_sum {H : ℝ → Space → ℝ} (hQ : Window Q 1) (hz : ∀ τ y, 1 < ‖y‖ → H τ y = 0)
    (hH : ∀ δ : ℝ, 0 < δ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, |H τ y - cellMass τ * Q y| ≤ δ * cellMass τ)
    (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ, (10:ℝ) ≤ N*τ → ∀ x : Space, ‖x‖ ≤ 8 →
      |∑ n ∈ box N, H τ (x-grid τ n) - ∫ y, Q y| ≤ δ := by
  have hs := solid_pos
  have hC : 0 < (1+3)^3 * solid := by positivity
  filter_upwards [grid_sum hQ.continuous hQ.outside zero_le_one le_rfl (half_pos hδ),
    hH (δ/2/((1+3)^3*solid)) (by positivity),Ioo_mem_nhdsGT zero_lt_one] with τ h₁ h₂ hτ N hN x hx
  have h₃ := count_near hτ.1 hτ.2.le N zero_le_one x
  have hw : 0 < cellMass τ := cell_mass hτ.1
  have hd : |∑ n ∈ box N, H τ (x-grid τ n) - cellMass τ * ∑ n ∈ box N, Q (x-grid τ n)| ≤ δ/2 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => ?_ :
      _ ≤ ∑ n ∈ box N, δ/2/((1+3)^3*solid) * (cellMass τ * if ‖x-grid τ n‖ ≤ 1 then 1 else 0)).trans ?_)
    · split
      · rw [mul_one]
        exact h₂ _
      · rename_i hf
        rw [hz τ _ (not_le.mp hf),hQ.outside _ (not_le.mp hf)]
        simp
    · rw [← Finset.mul_sum,← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (div_mul_cancel₀ _ hC.ne')
  have he := abs_sub_le (∑ n ∈ box N, H τ (x-grid τ n)) (cellMass τ * ∑ n ∈ box N, Q (x-grid τ n)) (∫ y, Q y)
  linarith only [he,hd,h₁ N hN x hx]

/-- The clock window with the bounds that do not depend on the cells. -/
structure Tuned (U ζ : Space → ℝ) (ρ C : ℝ) : Prop where
  core : Core U
  window : Window ζ 1
  pos : 0 < ρ
  hollow : ∀ x, ‖x‖ ≤ ρ → ζ x = 0
  cap : ∀ y, ‖y‖ ≤ 1 → pot U ζ y ≤ C
  one : 1 ≤ C

namespace Tuned

theorem inside (h : Tuned U ζ ρ C) {y : Space} (hy : ζ y ≠ 0) : ‖y‖ ≤ 1 := by
  by_contra! hn
  exact hy (h.window.outside y hn)

/-- The mark in front of a profile with small relative error. -/
theorem front (h : Tuned U ζ ρ C) {T : ℝ → Space → ℝ} {S : Space → ℝ}
    (hT : ∀ δ : ℝ, 0 < δ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, ζ y ≠ 0 → |T τ y - cellMass τ * S y| ≤ δ * cellMass τ)
    (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, |ζ y * T τ y - cellMass τ * (ζ y * S y)| ≤ δ * cellMass τ := by
  obtain ⟨K,hK,hk⟩ := h.window.capped
  filter_upwards [hT (δ/K) (by positivity),self_mem_nhdsWithin] with τ hh hτ y
  have hw : 0 < cellMass τ := cell_mass hτ
  rw [mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg (h.window.nonneg y)]
  by_cases h0 : ζ y = 0
  · rw [h0,zero_mul]
    positivity
  refine (mul_le_mul (hk y) (hh y h0) (abs_nonneg _) hK.le).trans_eq ?_
  field_simp

/-- One further mark keeps a small relative error. -/
theorem next (h : Tuned U ζ ρ C) {T : ℝ → Space → ℝ} {S : Space → ℝ} (hTc : ∀ᶠ τ : ℝ in 𝓝[>] 0, Continuous (T τ))
    (hTn : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ x, 0 ≤ T τ x) (hS : Window (fun y => ζ y * S y) 1)
    (hT : ∀ δ : ℝ, 0 < δ → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, ζ y ≠ 0 → |T τ y - cellMass τ * S y| ≤ δ * cellMass τ)
    (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, ζ y ≠ 0 →
      |chained U ζ (T τ) y - cellMass τ * chained U ζ S y| ≤ δ * cellMass τ := by
  have hC := zero_lt_one.trans_le h.one
  filter_upwards [hT (δ/C) (by positivity),hTc,hTn,self_mem_nhdsWithin] with τ hh hc hn hτ y hy
  have hw : 0 < cellMass τ := cell_mass hτ
  refine (h.core.replace_mark h.window (Core.times h.window hc hn) hS hh y).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.cap y (h.inside hy)) (by positivity)).trans_eq ?_
  field_simp

theorem cell_continuous (h : Tuned U ζ ρ C) (hτ : 0 < τ) : Continuous (pot U (cell τ)) :=
  h.core.pot_continuous (cell_window hτ)
theorem cell_nonneg (h : Tuned U ζ ρ C) (hτ : 0 < τ) (x : Space) : 0 ≤ pot U (cell τ) x :=
  h.core.pot_nonneg (cell_window hτ).nonneg x

theorem sum_one (h : Tuned U ζ ρ C) (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ, (10:ℝ) ≤ N*τ →
    ∀ x : Space, ‖x‖ ≤ 8 →
      |∑ n ∈ box N, ζ (x-grid τ n) * pot U (cell τ) (x-grid τ n) - pot U ζ 0| ≤ δ := by
  have hw := h.core.hollow_window h.window h.pos h.hollow
  rw [← h.core.total_one]
  exact profile_sum (H := fun τ y => ζ y * pot U (cell τ) y) hw
    (fun τ y hy => by simp only [h.window.outside y hy,zero_mul])
    (fun δ hδ => h.front (fun δ hδ => h.core.cell_kernel h.window h.pos h.hollow hδ) hδ) hδ

theorem sum_two (h : Tuned U ζ ρ C) (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ, (10:ℝ) ≤ N*τ →
    ∀ x : Space, ‖x‖ ≤ 8 →
      |∑ n ∈ box N, ζ (x-grid τ n) * chained U ζ (pot U (cell τ)) (x-grid τ n) -
        chained U ζ (pot U ζ) 0| ≤ δ := by
  have hw := h.core.hollow_window h.window h.pos h.hollow
  rw [← h.core.total_two h.window hw]
  refine profile_sum (H := fun τ y => ζ y * chained U ζ (pot U (cell τ)) y) (h.core.mark h.window hw)
    (fun τ y hy => by simp only [h.window.outside y hy,zero_mul])
    (fun δ hδ => h.front (fun δ hδ => h.next ?_ ?_ hw
      (fun δ hδ => h.core.cell_kernel h.window h.pos h.hollow hδ) hδ) hδ) hδ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using h.cell_continuous hτ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using h.cell_nonneg hτ

theorem sum_three (h : Tuned U ζ ρ C) (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ, (10:ℝ) ≤ N*τ →
    ∀ x : Space, ‖x‖ ≤ 8 →
      |∑ n ∈ box N, ζ (x-grid τ n) * chained U ζ (chained U ζ (pot U (cell τ))) (x-grid τ n) -
        chained U ζ (chained U ζ (pot U ζ)) 0| ≤ δ := by
  have hw := h.core.hollow_window h.window h.pos h.hollow
  have hw₂ : Window (fun y => ζ y * chained U ζ U y) 1 := h.core.mark h.window hw
  rw [← h.core.total_three h.window hw]
  refine profile_sum (H := fun τ y => ζ y * chained U ζ (chained U ζ (pot U (cell τ))) y)
    (h.core.mark h.window hw₂) (fun τ y hy => by simp only [h.window.outside y hy,zero_mul])
    (fun δ hδ => h.front (fun δ hδ => h.next ?_ ?_ hw₂ (fun δ hδ => h.next ?_ ?_ hw
      (fun δ hδ => h.core.cell_kernel h.window h.pos h.hollow hδ) hδ) hδ) hδ) hδ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using
      h.core.chained_continuous h.window (h.cell_continuous hτ) (h.cell_nonneg hτ)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using
      h.core.chained_nonneg h.window (h.cell_continuous hτ) (h.cell_nonneg hτ)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using h.cell_continuous hτ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using h.cell_nonneg hτ

end Tuned

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
