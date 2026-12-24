module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Space

/-! Orthogonal components of a reading by polynomial degree,
center-kernel/projection.md, lines 176–190. Every component is represented
by a visible polynomial of that degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram Finset
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N}

/-- Readings of visible polynomials of degree at most `n`. -/
def layer (I : Type) [Fintype I] (a b : Fin N) (n : ℕ) : Submodule ℝ (Space I N) :=
  (Subalgebra.toSubmodule (visible I a b) ⊓ restrictTotalDegree (I × Fin N) ℝ n).map read

theorem mem_layer {n : ℕ} {y : Space I N} : y ∈ layer I a b n ↔
    ∃ p ∈ visible I a b, p.totalDegree ≤ n ∧ read p = y := by
  constructor
  · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
    exact ⟨p, hp, (mem_restrictTotalDegree _ _ _).mp hn, rfl⟩
  · rintro ⟨p, hp, hn, rfl⟩
    exact ⟨p, ⟨hp, (mem_restrictTotalDegree _ _ _).mpr hn⟩, rfl⟩

instance (n : ℕ) : FiniteDimensional ℝ (layer (N := N) I a b n) := by
  have : FiniteDimensional ℝ ↥(Subalgebra.toSubmodule (visible I a b) ⊓
      restrictTotalDegree (I × Fin N) ℝ n) :=
    Submodule.finiteDimensional_of_le (inf_le_right (a := Subalgebra.toSubmodule (visible I a b)))
  exact inferInstanceAs (FiniteDimensional ℝ
    ↥((Subalgebra.toSubmodule (visible I a b) ⊓ restrictTotalDegree (I × Fin N) ℝ n).map read))

theorem layer_mono {n m : ℕ} (h : n ≤ m) : layer (N := N) I a b n ≤ layer I a b m := by
  intro y hy
  obtain ⟨p, hp, hn, he⟩ := mem_layer.mp hy
  exact mem_layer.mpr ⟨p, hp, hn.trans h, he⟩

/-- The projection of a reading to degree at most `n`. -/
def cut (a b : Fin N) (y : Space I N) (n : ℕ) : Space I N := (layer I a b n).starProjection y

theorem cut_mem (y : Space I N) (n : ℕ) : cut a b y n ∈ layer I a b n :=
  Submodule.starProjection_apply_mem _ _

theorem inner_cut (y : Space I N) {n : ℕ} {z : Space I N} (hz : z ∈ layer I a b n) :
    ⟪cut a b y n, z⟫_ℝ = ⟪y, z⟫_ℝ := by
  have h := Submodule.starProjection_inner_eq_zero (K := layer I a b n) y z hz
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- The increments of the degree projections. -/
def step (a b : Fin N) (y : Space I N) : ℕ → Space I N
  | 0 => cut a b y 0
  | n + 1 => cut a b y (n + 1) - cut a b y n

theorem step_mem (y : Space I N) (n : ℕ) : step a b y n ∈ layer I a b n := by
  cases n with
  | zero => exact cut_mem y 0
  | succ n => exact sub_mem (cut_mem y _) (layer_mono n.le_succ (cut_mem y n))

theorem sum_step (y : Space I N) (n : ℕ) : ∑ k ∈ range (n + 1), step a b y k = cut a b y n := by
  induction n with
  | zero => simp [step]
  | succ n ih => rw [sum_range_succ, ih, step, add_sub_cancel]

theorem inner_step (y : Space I N) {n k : ℕ} (h : n < k) {z : Space I N}
    (hz : z ∈ layer I a b n) : ⟪step a b y k, z⟫_ℝ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  have h' : n ≤ k := Nat.lt_succ_iff.mp h
  rw [step, inner_sub_left, inner_cut y (layer_mono h.le hz), inner_cut y (layer_mono h' hz),
    sub_self]

theorem sum_norm_step (y : Space I N) (n : ℕ) :
    ∑ k ∈ range (n + 1), ‖step a b y k‖ ^ 2 = ‖cut a b y n‖ ^ 2 := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    have h : cut a b y (n + 1) = cut a b y n + step a b y (n + 1) := by
      rw [step, add_sub_cancel]
    rw [sum_range_succ, ih, h, norm_add_sq_real, real_inner_comm,
      inner_step y n.lt_succ_self (cut_mem y n)]
    ring

theorem summable_step (y : Space I N) : Summable fun k => ‖step a b y k‖ ^ 2 := by
  refine summable_of_sum_range_le (c := ‖y‖ ^ 2) (fun _ => sq_nonneg _) fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_norm_step]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

/-- Visible representatives of all components. -/
theorem exists_component (a b : Fin N) (y : Space I N) : ∃ φ : ℕ → Poly I N,
    (∀ k, φ k ∈ visible I a b) ∧ (∀ k, (φ k).totalDegree ≤ k) ∧
    (Summable fun k => ‖read (φ k)‖ ^ 2) ∧
    (∀ n, ∀ q ∈ visible I a b, q.totalDegree ≤ n →
      ∑ k ∈ range (n + 1), ⟪read (φ k), read q⟫_ℝ = ⟪y, read q⟫_ℝ) ∧
    ∀ n k, n < k → ∀ q ∈ visible I a b, q.totalDegree ≤ n → ⟪read (φ k), read q⟫_ℝ = 0 := by
  choose φ hv hd he using fun k => mem_layer.mp (step_mem (a := a) (b := b) y k)
  refine ⟨φ, hv, hd, ?_, fun n q hq hn => ?_, fun n k h q hq hn => ?_⟩
  · simpa only [he] using summable_step y
  · have hz : read q ∈ layer I a b n := mem_layer.mpr ⟨q, hq, hn, rfl⟩
    simp only [he]
    rw [← sum_inner, sum_step, inner_cut y hz]
  · rw [he]
    exact inner_step y h (mem_layer.mpr ⟨q, hq, hn, rfl⟩)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
