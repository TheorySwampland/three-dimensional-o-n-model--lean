module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read

/-! Ordered labels with a common window, grouped by their site counts.
Removing one terminal label at a given site keeps the multiplicity of
all possible choices, including coincident labels. See
`large-charge/rejoining.md`, (3)–(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ)

/-- Sum over `k` independently labeled ends with weight `w`. -/
def labelSum : ℕ → ((I → ℕ) → ℝ) → ℝ
  | 0, F => F 0
  | k+1, F => ∑ i, w i * labelSum k (fun p => F (p + Pi.single i 1))

@[simp] theorem labelSum_zero (F : (I → ℕ) → ℝ) : labelSum w 0 F = F 0 := rfl

theorem labelSum_succ (k : ℕ) (F : (I → ℕ) → ℝ) :
    labelSum w (k + 1) F = ∑ i, w i * labelSum w k (fun p => F (p + Pi.single i 1)) := rfl

theorem labelSum_one (F : (I → ℕ) → ℝ) :
    labelSum w 1 F = ∑ i, w i * F (Pi.single i 1) := by
  simp only [labelSum_succ,labelSum_zero,zero_add]

theorem labelSum_add (k : ℕ) (F G : (I → ℕ) → ℝ) :
    labelSum w k (fun p => F p + G p) = labelSum w k F + labelSum w k G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    simp only [labelSum_succ]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_add,ih]

theorem labelSum_mul (k : ℕ) (c : ℝ) (F : (I → ℕ) → ℝ) :
    labelSum w k (fun p => c * F p) = c * labelSum w k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [labelSum_succ,labelSum_succ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih,mul_left_comm]

theorem labelSum_sum {J : Type} (k : ℕ) (s : Finset J) (F : J → (I → ℕ) → ℝ) :
    labelSum w k (fun p => ∑ j ∈ s, F j p) = ∑ j ∈ s, labelSum w k (F j) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [labelSum_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.mul_sum]
      exact congrArg (w j * ·) (ih (fun i p => F i (p + Pi.single j 1)))

theorem continuous_labelSum {A : Type*} [TopologicalSpace A] (k : ℕ)
    {F : (I → ℕ) → A → ℝ} (hc : ∀ p, Continuous (F p)) :
    Continuous fun x => labelSum w k (fun p => F p x) := by
  induction k generalizing F with
  | zero => exact hc 0
  | succ k ih =>
    simp only [labelSum_succ]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (ih fun p => hc (p + Pi.single i 1))

theorem labelSum_intervalIntegral (k : ℕ) {f : (I → ℕ) → ℝ → ℝ}
    (hc : ∀ p, Continuous (f p)) (x y : ℝ) :
    labelSum w k (fun p => ∫ t in x..y, f p t) =
      ∫ t in x..y, labelSum w k (fun p => f p t) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [labelSum_succ]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [intervalIntegral.integral_const_mul]
        exact congrArg (w i * ·) (ih (f := fun p => f (p + Pi.single i 1)) (fun _ => hc _))
    · intro i _
      exact ((continuous_const (y := w i)).mul
        (continuous_labelSum w k (fun p => hc (p + Pi.single i 1)))).intervalIntegrable _ _

theorem labelSum_integral {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) {μ : Measure Ω}
    {f : (I → ℕ) → Ω → ℝ} (hi : ∀ p, Integrable (f p) μ) :
    Integrable (fun x => labelSum w k (fun p => f p x)) μ ∧
    labelSum w k (fun p => ∫ x, f p x ∂μ) = ∫ x, labelSum w k (fun p => f p x) ∂μ := by
  induction k generalizing f with
  | zero => exact ⟨hi 0,rfl⟩
  | succ k ih =>
    have h (i : I) := ih (f := fun p => f (p + Pi.single i 1)) (fun _ => hi _)
    simp only [labelSum_succ]
    refine ⟨integrable_finsetSum _ (fun i _ => (h i).1.const_mul _),?_⟩
    rw [integral_finsetSum _ (fun i _ => (h i).1.const_mul _)]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(h i).2]

variable {w}

theorem labelSum_mono (hw : 0 ≤ w) (k : ℕ) {F G : (I → ℕ) → ℝ}
    (h : ∀ p, F p ≤ G p) : labelSum w k F ≤ labelSum w k G := by
  induction k generalizing F G with
  | zero => exact h 0
  | succ k ih =>
    rw [labelSum_succ,labelSum_succ]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih fun _ => h _) (hw i)

theorem labelSum_nonneg (hw : 0 ≤ w) (k : ℕ) {F : (I → ℕ) → ℝ}
    (h : ∀ p, 0 ≤ F p) : 0 ≤ labelSum w k F := by
  induction k generalizing F with
  | zero => exact h 0
  | succ k ih =>
    rw [labelSum_succ]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ih fun _ => h _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
