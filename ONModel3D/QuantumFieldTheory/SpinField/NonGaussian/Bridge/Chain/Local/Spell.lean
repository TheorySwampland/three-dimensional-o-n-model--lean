module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Both

/-! Spin expectations at a site as explicit sums of residual readings over the positions of all legs and marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Signed Prediction Projection Site
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal Topology ComplexConjugate
variable {P : Type}

section Sum
variable {I : Type} [Fintype I] [DecidableEq I] {a ψ : I → ℝ}

/-- The sum over the positions of k single legs. -/
def singles (a : I → ℝ) : ℕ → ((I → ℕ) → ℝ) → ℝ
  | 0, F => F 0
  | k+1, F => ∑ i, a i*singles a k fun p => F (p+Pi.single i 1)

/-- The sum over the positions of k double marks. -/
def doubles (ψ : I → ℝ) : ℕ → ((I → ℕ) → ℝ) → ℝ
  | 0, F => F 0
  | k+1, F => ∑ i, ψ i*doubles ψ k fun p => F (p+Occupation.double i)

theorem singles_nonneg (ha : 0 ≤ a) (k : ℕ) {F : (I → ℕ) → ℝ} (hF : ∀ p, 0 ≤ F p) : 0 ≤ singles a k F := by
  induction k generalizing F with
  | zero => exact hF 0
  | succ k ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (ih fun p => hF _)

theorem doubles_nonneg (hψ : 0 ≤ ψ) (k : ℕ) {F : (I → ℕ) → ℝ} (hF : ∀ p, 0 ≤ F p) : 0 ≤ doubles ψ k F := by
  induction k generalizing F with
  | zero => exact hF 0
  | succ k ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (hψ i) (ih fun p => hF _)

theorem lab_real (ha : 0 ≤ a) (k : ℕ) {F : (I → ℕ) → ℝ} (hF : ∀ p, 0 ≤ F p) (c : ℝ≥0∞) :
    lab (fun i => ENNReal.ofReal (a i)) k (fun p => c*ENNReal.ofReal (F p)) = c*ENNReal.ofReal (singles a k F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [lab,singles]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i) (singles_nonneg ha k fun p => hF _),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih fun p => hF _,ENNReal.ofReal_mul (ha i)]
    ring

theorem dbl_real (hψ : 0 ≤ ψ) (k : ℕ) {F : (I → ℕ) → ℝ} (hF : ∀ p, 0 ≤ F p) (c : ℝ≥0∞) :
    dbl (fun i => ENNReal.ofReal (ψ i)) k (fun p => c*ENNReal.ofReal (F p)) = c*ENNReal.ofReal (doubles ψ k F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [dbl,doubles]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hψ i) (doubles_nonneg hψ k fun p => hF _),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih fun p => hF _,ENNReal.ofReal_mul (hψ i)]
    ring
end Sum

variable (B : Place P) (x : B.I) {a ψ b : B.I → ℝ}

/-- A spin expectation at a site as a sum of residual readings. -/
theorem spin_sum (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (α β m k : ℕ) :
    B.spin (fun z => conj (B.here x z)^k*(planar a 1 z^α*(charge ψ z^m*conj (planar b 1 z)^β))) =
      singles a α fun u => doubles ψ m fun v => singles b β fun w =>
        Sector.residual B.graph 1 (u+v) (w+legsAt x k) := by
  rw [B.spin_word x ha hψ hb,nu]
  have h : Site.word B.graph a ψ b α β m 0 (legsAt x k) 1 = Z B.graph 1*ENNReal.ofReal
      (singles a α fun u => doubles ψ m fun v => singles b β fun w =>
        Sector.residual B.graph 1 (u+v) (w+legsAt x k)) := by
    have hr (p n : B.I → ℕ) : 0 ≤ Sector.residual B.graph 1 p n := Sector.residual_nonneg ..
    simp only [Site.word,tally,seen,lift,add_zero]
    rw [← lab_real ha α (fun u => doubles_nonneg hψ m fun v => singles_nonneg hb β fun w => hr _ _)]
    congr 1
    funext u
    rw [← dbl_real hψ m (fun v => singles_nonneg hb β fun w => hr _ _)]
    congr 1
    funext v
    rw [← lab_real hb β fun w => hr _ _]
  rw [h,mul_comm,ENNReal.mul_div_cancel_right (Z_pos _ _).ne' (Z_top _ _)]
  exact ENNReal.toReal_ofReal (singles_nonneg ha α fun u => doubles_nonneg hψ m fun v =>
    singles_nonneg hb β fun w => Sector.residual_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
