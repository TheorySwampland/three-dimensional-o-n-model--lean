module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Ratio

/-! A one-step contraction for every integral moment of order at least 128.
The source on the smaller cube is itself the prediction of the original
reading. Consequently the inhomogeneous term only uses that prediction's
first absolute moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment

open QuantumFieldTheory.SpinField Planar Planar.Scaling Planar.Scaling.Thermal
open Thermal.Heated.Rigid.Truncate (high high_nonneg high_pow)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row prediction gibbsAverage freeCube)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Critical
open Stress.Fixed.Construction.Displacement.Odd (count count_pos)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg)
open Heated.Rigid (continuous_update)

private theorem split_bound {a t c D u v : ℝ} {k : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hc : 0 < c) (hD : 0 < D) (hu : 0 ≤ u)
    (h₀ : v^(k+1) ≤ c * u^(k+1)) (h₁ : D*t ≤ u → v^(k+1) ≤ a^(k+1)*u^(k+1)) :
    v ≤ ((1+c)*D)*t + a*u := by
  rcases le_total (D*t) u with h | h
  · have hh : v ≤ a*u := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k)
      (by positivity) ((h₁ h).trans_eq (mul_pow _ _ _).symm)
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  have h₂ : c ≤ (1+c)^(k+1) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by linarith only [hc]) (Nat.succ_ne_zero k))
  have hh : v ≤ (1+c)*u := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (by positivity)
    rw [mul_pow]
    exact h₀.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [mul_assoc (1+c) D]
  exact (hh.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem estimate (P : ℕ) (hP : 128 ≤ P) {η : ℝ} (hη : 0 < η) :
    ∃ b K : ℕ, ∃ M : ℝ, 2 ≤ b ∧ 16 ≤ K ∧ 0 < M ∧
      ∀ β ν, Row β ν → ∀ r : ℕ, b ≤ r → ∀ X : Observable, Continuous X →
        DependsOn X (box r : Set Site) →
        high β P X (K*r) ≤ M * prediction β X r + (η * (K:ℝ)^(-(95/32:ℝ))) * high β P X r := by
  cases P with
  | zero => omega
  | succ k =>
    obtain ⟨b,F,B,C,hb,_,_,hC,he⟩ := Heated.Rigid.Truncate.Moment.budget
      (k := k) (by omega) (1523*(k+1)+1)
    obtain ⟨K,d,δ,hK,hd,hδ,hs,hn,hg⟩ := ratio (B := B) hη F k hP
    have hc := count_pos d
    refine ⟨b,K,(1+C)*count d^(3*k),hb,hK,by positivity,?_⟩
    intro β ν hν r hr X hX hx
    let Y := gibbsAverage β (box (r-1)) X
    have hY : Continuous Y := continuous_update _ hX
    have hy : DependsOn Y (box r : Set Site) :=
      (Detect.wall_dependsOn (by omega : 0 < r) hX.measurable hx).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)
    have h₁ : normMoment β r 1 Y = prediction β X r := by
      simp only [normMoment,pow_one,Y,Detect.prediction]
    have h₂ : normMoment β r (k+1) Y = high β (k+1) X r ^ (k+1) := by
      rw [high_pow β (Nat.succ_pos k)]
      rfl
    have hr' : r ≤ K*r := Nat.le_mul_of_pos_left _ (by omega)
    have h₃ : high β (k+1) Y (K*r) = high β (k+1) X (K*r) := by
      unfold high Y
      rw [Detect.gibbsAverage_tower (Cut.box_subset (Nat.sub_le_sub_right hr' 1)) (.of_continuous hX)]
    rw [← h₁, ← h₃]
    obtain ⟨h₀,h₄⟩ := he β ν hν d r (K*r) hd hr (hg r).1 Y hY hy _ (high_nonneg ..) h₂.le
    refine split_bound (by positivity) (normMoment_nonneg ..) hC (by positivity)
      (high_nonneg ..) h₀ fun hu => ?_
    exact (h₄ δ hδ hn (hg r).2 hu).trans (mul_le_mul_of_nonneg_right hs
      (pow_nonneg (high_nonneg ..) _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment
