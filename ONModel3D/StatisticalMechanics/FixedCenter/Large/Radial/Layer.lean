module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Jacobi

/-! Components of a square integrable reading of the lengths by total degree,
center-kernel/projection.md, lines 176–190. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial Finset
open scoped InnerProductSpace

variable {P : Type} [Fintype P] {n : ℕ} {R : ℝ}

/-- Polynomials of the lengths as square integrable readings. -/
def trace (n : ℕ) (R : ℝ) : MvPolynomial P ℝ →ₗ[ℝ] Room P n R := (place n R).comp val.toLinearMap

theorem inner_trace (φ ψ : MvPolynomial P ℝ) :
    ⟪trace n R φ, trace n R ψ⟫_ℝ = flat n R (val (φ * ψ)) := by
  rw [map_mul]
  exact inner_place _ _

theorem norm_trace_sq (φ : MvPolynomial P ℝ) :
    ‖trace n R φ‖ ^ 2 = flat n R (val (φ * φ)) := by
  rw [← real_inner_self_eq_norm_sq, inner_trace]

/-- Polynomials of total degree at most `k`. -/
def layer (P : Type) [Fintype P] (n : ℕ) (R : ℝ) (k : ℕ) : Submodule ℝ (Room P n R) :=
  (restrictTotalDegree P ℝ k).map (trace n R)

theorem mem_layer {k : ℕ} {y : Room P n R} : y ∈ layer P n R k ↔
    ∃ φ : MvPolynomial P ℝ, φ.totalDegree ≤ k ∧ trace n R φ = y := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, (mem_restrictTotalDegree _ _ _).mp hφ, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, (mem_restrictTotalDegree _ _ _).mpr hφ, rfl⟩

instance (k : ℕ) : FiniteDimensional ℝ (layer P n R k) :=
  inferInstanceAs (FiniteDimensional ℝ ((restrictTotalDegree P ℝ k).map (trace n R)))

theorem layer_mono {k l : ℕ} (h : k ≤ l) : layer P n R k ≤ layer P n R l := by
  intro y hy
  obtain ⟨φ, hφ, he⟩ := mem_layer.mp hy
  exact mem_layer.mpr ⟨φ, hφ.trans h, he⟩

/-- The projection to total degree at most `k`. -/
def cut (y : Room P n R) (k : ℕ) : Room P n R := (layer P n R k).starProjection y

theorem cut_mem (y : Room P n R) (k : ℕ) : cut y k ∈ layer P n R k :=
  Submodule.starProjection_apply_mem _ _

theorem inner_cut (y : Room P n R) {k : ℕ} {z : Room P n R} (hz : z ∈ layer P n R k) :
    ⟪cut y k, z⟫_ℝ = ⟪y, z⟫_ℝ := by
  have h := Submodule.starProjection_inner_eq_zero (K := layer P n R k) y z hz
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- The increments of the projections. -/
def step (y : Room P n R) : ℕ → Room P n R
  | 0 => cut y 0
  | k + 1 => cut y (k + 1) - cut y k

theorem step_mem (y : Room P n R) (k : ℕ) : step y k ∈ layer P n R k := by
  cases k with
  | zero => exact cut_mem y 0
  | succ k => exact sub_mem (cut_mem y _) (layer_mono k.le_succ (cut_mem y k))

theorem sum_step (y : Room P n R) (l : ℕ) : ∑ k ∈ range (l + 1), step y k = cut y l := by
  induction l with
  | zero => simp [step]
  | succ l ih => rw [sum_range_succ, ih, step, add_sub_cancel]

theorem inner_step (y : Room P n R) {l k : ℕ} (h : l < k) {z : Room P n R}
    (hz : z ∈ layer P n R l) : ⟪step y k, z⟫_ℝ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  have h' : l ≤ k := Nat.lt_succ_iff.mp h
  rw [step, inner_sub_left, inner_cut y (layer_mono h.le hz), inner_cut y (layer_mono h' hz),
    sub_self]

theorem sum_norm_step (y : Room P n R) (l : ℕ) :
    ∑ k ∈ range (l + 1), ‖step y k‖ ^ 2 = ‖cut y l‖ ^ 2 := by
  induction l with
  | zero => simp [step]
  | succ l ih =>
    have h : cut y (l + 1) = cut y l + step y (l + 1) := by rw [step, add_sub_cancel]
    rw [sum_range_succ, ih, h, norm_add_sq_real, real_inner_comm,
      inner_step y l.lt_succ_self (cut_mem y l)]
    ring

theorem summable_step (y : Room P n R) : Summable fun k => ‖step y k‖ ^ 2 := by
  refine summable_of_sum_range_le (c := ‖y‖ ^ 2) (fun _ => sq_nonneg _) fun l => ?_
  cases l with
  | zero => simp
  | succ l =>
    rw [sum_norm_step]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

/-- Polynomial representatives of all components. -/
theorem exists_component (y : Room P n R) : ∃ φ : ℕ → MvPolynomial P ℝ,
    (∀ k, (φ k).totalDegree ≤ k) ∧ (Summable fun k => ‖trace n R (φ k)‖ ^ 2) ∧
    (∀ l, ∀ q : MvPolynomial P ℝ, q.totalDegree ≤ l →
      ∑ k ∈ range (l + 1), ⟪trace n R (φ k), trace n R q⟫_ℝ = ⟪y, trace n R q⟫_ℝ) ∧
    ∀ l k, l < k → ∀ q : MvPolynomial P ℝ, q.totalDegree ≤ l →
      ⟪trace n R (φ k), trace n R q⟫_ℝ = 0 := by
  choose φ hd he using fun k => mem_layer.mp (step_mem y k)
  refine ⟨φ, hd, ?_, fun l q hq => ?_, fun l k h q hq => ?_⟩
  · simpa only [he] using summable_step y
  · have hz : trace n R q ∈ layer P n R l := mem_layer.mpr ⟨q, hq, rfl⟩
    simp only [he]
    rw [← sum_inner, sum_step, inner_cut y hz]
  · rw [he]
    exact inner_step y h (mem_layer.mpr ⟨q, hq, rfl⟩)


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
