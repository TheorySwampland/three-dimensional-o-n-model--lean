module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-root covariance is controlled by the two actual matched
magnetic scales on disjoint cubes. The precision loss is linear at
the level of norms for every positive even moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord observedSites mem_observedSites)
open Equator.Window.Bridge Equator.Window.Prediction

theorem pair {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    {n : ℕ} (hn : 0 < n) (he : Even n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r s : ℕ) {Λ : Finset Site} {ι : Type} [Fintype ι]
      {E : ℝ} (Y : Channel ↥Λ ι) (S : Finset ↥Λ) (i j : Fin 2) (x y : ↥Λ),
      move x.val (box (r+1)) ⊆ Λ → move y.val (box (s+1)) ⊆ Λ →
      (∀ z ∈ S, z.val ∉ move x.val (box r) ∧ z.val ∉ move y.val (box s)) →
      (r:ℝ)+1+s < dist x.val y.val → (∀ k, 0 ≤ Y.amp k) →
      (∀ k, Y.price k ≤ E/boxSum μ r) → (∀ k, Y.price k ≤ E/boxSum μ s) →
      Y.moment (freeGraph betaChi_pos.le Λ) S i j x y n ≤
        (K * (1+|E|) * Equator.Window.Prediction.magnetic μ r * Equator.Window.Prediction.magnetic μ s)^n := by
  obtain ⟨K,hK,h⟩ := estimate hμ ht (Nat.mul_pos hn (by decide)) (he.mul_right 2)
  refine ⟨2*K^2, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK),
    fun r s Λ ι _ E Y S i j x y hx hy hs hd hY hEr hEs => ?_⟩
  let X := move x.val (box r)
  let Z := move y.val (box s)
  let D := outside Λ X Z
  let g := freeGraph betaChi_pos.le Λ
  let P := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic μ r
  let Q := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic μ s
  have hD : S ⊆ D := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs z hz⟩
  have hsplit : Split g D (observedSites Λ X) :=
    split_cubes _ Λ (fun _ hu _ hv => apart hd hu hv)
  have h₁ : x ∈ observedSites Λ X := (mem_observedSites ..).mpr (center_mem ..)
  have h₂ : y ∉ observedSites Λ X := by
    intro hy
    exact (apart hd ((mem_observedSites ..).mp hy) (center_mem ..)).not_ge
      (by rw [dist_self]; exact zero_le_one)
  have hP : 0 ≤ P := mul_nonneg
    (mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)) (magnetic_pos hμ _).le
  have hQ : 0 ≤ Q := mul_nonneg
    (mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)) (magnetic_pos hμ _).le
  have hr : Y.estimate g D (coord i x) (n*2) ≤ (P^n)^2 := by
    rw [← pow_mul]
    exact h r Y D i x hx (fun _ hz => (Finset.mem_filter.mp hz).2.1) hY hEr
  have hq : Y.estimate g D (coord j y) (n*2) ≤ (Q^n)^2 := by
    rw [← pow_mul]
    exact h s Y D j y hy (fun _ hz => (Finset.mem_filter.mp hz).2.2) hY hEs
  refine (Y.two_roots_even g S hD hsplit hn he h₁ h₂
    (pow_nonneg hP _) (pow_nonneg hQ _) hr hq).trans_eq ?_
  rw [← mul_pow, ← mul_pow]
  congr 1
  calc
    2 * (P*Q) = 2*K^2 * (Real.sqrt (1+|E|))^2 * Equator.Window.Prediction.magnetic μ r * Equator.Window.Prediction.magnetic μ s := by
      unfold P Q
      ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root
end
