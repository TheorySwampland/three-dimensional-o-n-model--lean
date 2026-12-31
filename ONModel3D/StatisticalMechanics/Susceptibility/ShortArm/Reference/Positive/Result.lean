module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive.Pair

/-! The weighted transverse Ward estimate on the actual periodic graph
gives the same decay rate for every choice of field and transverse
coordinates. The field in the action is the unscaled parameter h. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive

open Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open FixedCenter.Large.Response (tilt)
open Stiffness.Slab (torusKernel)
open LeeYang (mean)

variable {N : ℕ+} {β h : ℝ} {j a : Fin N}

theorem pair_le (hβ : 0 < β) (hh : 0 < h) (haj : a ≠ j)
    {L : Side} {x y : Site} (hl : Kernel.lift (project L (x-y)) = x-y) :
    mean (tilt β (project L) j h)
        (fun σ => (σ (project L x)).val a * (σ (project L y)).val a) ≤
      2 / h * Real.exp (-(Real.log (1 + h / (12 * β)) * (rad (x-y) : ℝ))) := by
  let c := Real.log (1 + h / (12 * β))
  have hc : 0 < c := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hs : 12 * (β * (Real.exp c - 1)) ≤ h := by
    rw [Real.exp_log (by positivity),add_sub_cancel_left]
    exact le_of_eq (by field_simp)
  rw [mean_eq]
  refine le_trans (b := 2 / h * Real.exp
    (-(c * ExternalField.length (Kernel.lift (project L (x-y)))))) ?_ ?_
  · rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
    exact (Finset.single_le_sum (f := fun z : Cube L =>
      Real.exp (c * ExternalField.length (Kernel.lift z)) * torusKernel j a β h (project L) z)
      (fun z _ => mul_nonneg (Real.exp_pos _).le (Kernel.torus_nonneg haj.symm hβ.le z))
      (Finset.mem_univ _)).trans (Kernel.torus_weighted haj.symm hβ.le hh hc.le hs L)
  · rw [hl]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Kernel.rad_le_length _) hc.le))) (by positivity)

theorem uniform (N : ℕ+) (hβ : 0 < β) (hh : 0 < h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, ∀ᶠ L : Side in atTop,
      Set.InjOn (project L) (box (r+2) : Set Site) ∧
      ∀ j a : Fin N, a ≠ j → ∀ x ∈ box r, ∀ y ∈ box r,
        mean (tilt β (project L) j h)
          (fun σ => (σ (project L x)).val a * (σ (project L y)).val a) ≤
          C * Real.exp (-(c * (rad (x-y) : ℝ))) := by
  refine ⟨Real.log (1 + h / (12 * β)),2/h,Real.log_pos (lt_add_of_pos_right _ (by positivity)),
    by positivity,fun r => ?_⟩
  have he : ∀ᶠ L : Side in atTop, ∀ x ∈ box r, ∀ y ∈ box r,
      Kernel.lift (project L (x-y)) = x-y :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      Kernel.eventually_lift_project (x-y)
  filter_upwards [Kernel.eventually_injOn (box (r+2)),he] with L hi hl
  exact ⟨hi,fun _ _ haj x hx y hy => pair_le hβ hh haj (hl x hx y hy)⟩

theorem decay (hβ : 0 < β) (j : Fin N) (hh : 0 < h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, ∀ᶠ L : Side in atTop,
      Set.InjOn (project L) (box (r+2) : Set Site) ∧
      ∀ a : Fin N, a ≠ j → ∀ x ∈ box r, ∀ y ∈ box r,
        mean (tilt β (project L) j h)
          (fun σ => (σ (project L x)).val a * (σ (project L y)).val a) ≤
          C * Real.exp (-(c * (rad (x-y) : ℝ))) := by
  obtain ⟨c,C,hc,hC,he⟩ := uniform N hβ hh
  exact ⟨c,C,hc,hC,fun r => (he r).mono fun _ hL => ⟨hL.1,hL.2 j⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive
