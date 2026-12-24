module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Ring

/-! The difference between the square of the conditional magnetization and the
matrix of equal charges is positive semidefinite. Its minors bound the
matrix from below, uniform-phase-diagram/arm/component.md, (2), and
arm/rotation.md, (4), second item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

theorem charged_exchange (u v : E → I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) {i j : Fin N}
    (hij : i ≠ j) : Charged i j (exchange (N := N) u v A) := by
  have hc := (charged_zero I hij).edges hij Finset.univ u v hA
  simp only [zero_add] at hc
  exact hc

theorem split_sum_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (w : I → ℝ) :
    ∑ i, ∑ j, w i * w j * split a b u v J h σ i j ≤ (∑ i, w i * magnet a b u v J h σ i)^2 := by
  let A := edgeCoupling a b u v J σ
  let g := siteField a b h σ
  let z (i : I) := w i * radius a b (σ i)
  have h01 : (1 : Fin (2 : ℕ+)) ≠ 0 := by decide
  have hA : ∀ e, 0 ≤ A e := edgeCoupling_nonneg hJ σ
  have hc := (charged_exchange u v hA h01).square_sub_le h01
    (h := fun i _ => g i) (siteField_nonneg hh σ) z
  have hf (η : I → Spin 2) : exchange u v A η + linearField 1 (fun i _ => g i) η =
      rotorAction u v A g η := by
    rw [rotorAction, linearField, projection]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [show (Finset.univ.erase (1 : Fin (2 : ℕ+))) = {0} by decide, Finset.sum_singleton]
  simp only [hf] at hc
  have h1 : mean (rotorAction u v A g) (projection z 0) =
      ∑ i, w i * magnet a b u v J h σ i := by
    have he : bracket a b u v J h σ (fun x => ∑ i, z i * XY.re (x i)) =
        mean (rotorAction u v A g) (projection z 0) := by
      rw [bracket_eq_mean]
      simp only [re_points]
      rfl
    have hi (i : I) : Continuous (fun x : I → Circle => z i * XY.re (x i)) :=
      continuous_const.mul (continuous_re i)
    rw [← he, bracket_sum _ hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bracket_const_mul, magnet, mul_assoc]
  have h2 : mean (rotorAction u v A g) (fun η => (projection z 0 η)^2 - (projection z 1 η)^2) =
      ∑ i, ∑ j, w i * w j * split a b u v J h σ i j := by
    have he : bracket a b u v J h σ (fun x => ∑ i, ∑ j, z i * z j * XY.re (x i * x j)) =
        mean (rotorAction u v A g) (fun η => (projection z 0 η)^2 - (projection z 1 η)^2) := by
      rw [bracket_eq_mean]
      refine congrArg _ (funext fun η => ?_)
      simp only [XY.real_mul, re_points, im_points, projection, sq, Finset.sum_mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hij (i j : I) : Continuous (fun x : I → Circle => z i * z j * XY.re (x i * x j)) :=
      continuous_const.mul (continuous_re_mul i j)
    rw [← he, bracket_sum _ fun i => continuous_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bracket_sum _ fun j => hij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bracket_const_mul, split]
    ring
  rwa [h1, h2] at hc

theorem split_self_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i : I) :
    split a b u v J h σ i i ≤ (magnet a b u v J h σ i)^2 := by
  classical
  have hs := split_sum_le (a := a) (b := b) (u := u) (v := v) hJ hh σ (Pi.single i 1)
  simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using hs

theorem split_minor (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    (magnet a b u v J h σ i * magnet a b u v J h σ j - split a b u v J h σ i j)^2 ≤
      ((magnet a b u v J h σ i)^2 - split a b u v J h σ i i) *
        ((magnet a b u v J h σ j)^2 - split a b u v J h σ j j) := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · exact le_of_eq (by ring)
  let m := magnet a b u v J h σ
  let M := split a b u v J h σ
  have hq (x : ℝ) : 0 ≤ (m i^2 - M i i) * (x * x) + (2 * (m i * m j - M i j)) * x +
      (m j^2 - M j j) := by
    have hs := split_sum_le (a := a) (b := b) (u := u) (v := v) hJ hh σ
      (x • Pi.single i 1 + Pi.single j 1)
    have h1 (f : I → ℝ) : ∑ k, (x • Pi.single i (1:ℝ) + Pi.single j 1 : I → ℝ) k * f k =
        x * f i + f j := by
      simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]
    have h2 : ∑ k, ∑ l, (x • Pi.single i (1:ℝ) + Pi.single j 1 : I → ℝ) k *
        (x • Pi.single i (1:ℝ) + Pi.single j 1 : I → ℝ) l * M k l =
          x * (x * M i i + M i j) + (x * M j i + M j j) := by
      simp only [mul_assoc, ← Finset.mul_sum, h1]
    rw [h1 m, h2, show M j i = M i j from split_comm σ j i] at hs
    linarith only [hs]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

/-- The second inequality of (4), without division. -/
theorem split_lower (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    split a b u v J h σ i i * magnet a b u v J h σ j ≤
      2 * magnet a b u v J h σ i * split a b u v J h σ i j := by
  let m := magnet a b u v J h σ
  let M := split a b u v J h σ
  have hi : 0 ≤ m i := magnet_nonneg hJ hh σ i
  have hj : 0 ≤ m j := magnet_nonneg hJ hh σ j
  have hd := split_minor (a := a) (b := b) (u := u) (v := v) hJ hh σ i j
  have hii : M i i ≤ m i^2 := split_self_le hJ hh σ i
  have hjj : 0 ≤ M j j := split_nonneg hJ hh σ j j
  have h0 : 0 ≤ M i i := split_nonneg hJ hh σ i i
  have hs : (2 * m i * (m i * m j - M i j))^2 ≤ ((2 * m i^2 - M i i) * m j)^2 := by
    have h1 : (m i * m j - M i j)^2 ≤ (m i^2 - M i i) * m j^2 :=
      hd.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hjj) (sub_nonneg.mpr hii))
    calc
      _ = 4 * m i^2 * (m i * m j - M i j)^2 := by ring
      _ ≤ 4 * m i^2 * ((m i^2 - M i i) * m j^2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (M i i)) (sq_nonneg (m j))]
  have hr : 0 ≤ (2 * m i^2 - M i i) * m j :=
    mul_nonneg (by nlinarith only [hii, sq_nonneg (m i)]) hj
  have hle := (le_abs_self _).trans (abs_le_of_sq_le_sq hs hr)
  change M i i * m j ≤ 2 * m i * M i j
  linarith only [hle]

/-- The fourth power of the magnetization, with one factor of the squared radius kept. -/
theorem magnet_pow_four_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i : I) :
    (magnet a b u v J h σ i)^4 ≤ (radius a b (σ i))^2 * split a b u v J h σ i i := by
  have hp := XY.fourier_power_le (charge u v) (coupling_nonneg (a := a) (b := b) u v hJ hh σ)
    (XY.evaluation i) 2
  rw [← bracket_character, ← bracket_character] at hp
  have he : bracket a b u v J h σ (fun x => XY.re ((XY.evaluation i ^ 2) x)) =
      bracket a b u v J h σ (fun x => XY.re (x i * x i)) :=
    congrArg _ (funext fun x => congrArg XY.re (sq (x i)))
  rw [he] at hp
  calc
    _ = (radius a b (σ i))^4 *
        (bracket a b u v J h σ (fun x => XY.re (XY.evaluation i x)))^(2^2) := mul_pow _ _ 4
    _ ≤ (radius a b (σ i))^4 * bracket a b u v J h σ (fun x => XY.re (x i * x i)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      rw [split]
      ring

theorem magnet_pow_four_le_split (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N)
    (i : I) : (magnet a b u v J h σ i)^4 ≤ split a b u v J h σ i i :=
  (magnet_pow_four_le hJ hh σ i).trans (mul_le_of_le_one_left (split_nonneg hJ hh σ i i)
    (pow_le_one₀ (radius_nonneg _) (radius_le_one _)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
