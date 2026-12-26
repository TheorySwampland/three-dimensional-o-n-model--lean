module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Couple

/-! Horizontal translations act simultaneously on the layers of the stationary pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

theorem transition_fixed (β : ℝ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (Vacuum.law N L) (Vacuum.law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t)
    (hm : 0 < m) (x y : Layer N L) :
    P N L β m (u x) (u y) = P N L β m x y := by
  have h₁ (x y : Layer N L) : P N L β 1 (u x) (u y) = P N L β 1 x y := by
    have h := P_one β (u x) (u y)
    rw [wave_fixed β u hu hk,wave_fixed β u hu hk,hk,← P_one] at h
    exact mul_right_cancel₀ (mul_pos (mul_pos (Vacuum.lead_pos _ _ _) (wave_pos β x))
      (wave_pos β y)).ne' h
  change 1 ≤ m at hm
  induction m,hm using Nat.le_induction generalizing x y with
  | base => exact h₁ x y
  | succ m hm ih =>
    rw [P_add β hm Nat.one_pos,P_add β hm Nat.one_pos]
    rw [← (preserving β u hu hk).integral_comp u.measurableEmbedding]
    refine integral_congr_ae <| ae_of_all _ fun z => ?_
    dsimp only
    rw [ih,h₁]

theorem couple_fixed (β : ℝ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (Vacuum.law N L) (Vacuum.law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t)
    (m : ℕ) {F : Layer N L × Layer N L → ℝ} (hF : Continuous F) :
    (∫ z, F (u z.1,u z.2) ∂couple N L β m) = ∫ z, F z ∂couple N L β m := by
  have hp := preserving β u hu hk
  cases m with
  | zero =>
    have he : Continuous fun z : Layer N L × Layer N L => F (u z.1,u z.2) :=
      hF.comp ((u.continuous.comp continuous_fst).prodMk (u.continuous.comp continuous_snd))
    rw [couple_zero β he,couple_zero β hF]
    exact hp.integral_comp u.measurableEmbedding (fun s => F (s,s))
  | succ m =>
    rw [couple_pos N L β (Nat.succ_pos m),Stationary.integral_pair, Stationary.integral_pair]
    refine Eq.trans ?_ ((hp.prod hp).integral_comp
      (u.measurableEmbedding.prodMap u.measurableEmbedding) (fun z => P N L β (m+1) z.1 z.2 * F z))
    simp only [Prod.map, transition_fixed β u hu hk (Nat.succ_pos m)]

theorem corr_sub (N : ℕ+) (β : ℝ) (x y : Square L) (m : ℕ) :
    corr N L β (y-x) m = ∫ z, ⟪(z.1 x).val, (z.2 y).val⟫_ℝ ∂couple N L β m := by
  rw [corr_couple, ← couple_fixed β (Copy.translate N x)
    (Copy.translate_preserving N x) (Copy.kernel_translate β x) m (continuous_two N 0 (y-x))]
  simp only [Copy.translate_apply, zero_add,sub_add_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
