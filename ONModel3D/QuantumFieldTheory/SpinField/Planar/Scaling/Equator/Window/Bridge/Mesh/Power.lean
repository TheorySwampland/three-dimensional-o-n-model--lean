module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Sparse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform moment bound on a subset of a translated cube.
The coefficient is linear in the unnormalized separated-moment bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open NonGaussian.Encounter NonGaussian.NearLeg Filter MeasureTheory

variable {Ω : Type*} {A : Finset Site} {m L R : ℕ} {B ρ θ M C : ℝ} {o : Site}
    {w : Site → Ω → ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ}

theorem sparse_cube (s : Scale m (ρ+3*θ) L C) (hm : 0 < m) (hB : 0 ≤ B)
    (hW : Monotone W) (h : Marked W w A m R ρ B) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hM : 1 ≤ M) (hc : (A.card:ℝ) ≤ M) (n : ℕ) (hn : ∀ j < n, L^j ≤ R)
    (hA : A ⊆ cube o (3 * L^n)) :
    W ((∑ x ∈ A, w x)^m) ≤ C * (B * (M^θ)^m) * ((L^n : ℕ) : ℝ)^((3-(ρ+3*θ))*m) := by
  induction n generalizing o A with
  | zero =>
    rw [pow_zero] at hA ⊢
    rw [Nat.cast_one,Real.one_rpow,mul_one]
    rw [Nat.mul_one] at hA
    refine (h.base hW hm hB hA).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul s.base (le_mul_of_one_le_right hB
      (one_le_pow₀ (Real.one_le_rpow hM ht))) hB s.pos.le
  | succ n ih =>
    rw [pow_succ'] at hA ⊢
    have hl := Nat.one_le_pow n L (lt_of_lt_of_le (by decide) s.two)
    rw [Nat.cast_mul]
    refine (sparse_step h hW hB hl (hn n (by omega)) hA ht ht' hc
      (le_trans (by decide : 1 ≤ 2) s.two) ?_).trans
      (s.step (by exact_mod_cast hl : 0 < ((L^n : ℕ) : ℝ)) (by positivity))
    intro i
    have hu : window A o (L^n) i ⊆ A := Finset.inter_subset_left
    exact ih (o := corner o (L^n) i) (h.mono hu)
      ((Nat.cast_le.mpr (Finset.card_le_card hu)).trans hc)
      (fun j hj => hn j (by omega)) Finset.inter_subset_right

theorem sparse_power (s : Scale m (ρ+3*θ) L C) (hm : 0 < m) (hB : 0 ≤ B)
    (hW : Monotone W) (h : Marked W w A m R ρ B) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hR : 0 < R) (hA : A ⊆ cube o (3 * R)) :
    W ((∑ x ∈ A, w x)^m) ≤ (C * (L:ℝ)^((3-(ρ+3*θ))*m)) *
      (B * ((A.card:ℝ)^θ)^m) * (R:ℝ)^((3-(ρ+3*θ))*m) := by
  have hC := s.pos
  rcases A.eq_empty_or_nonempty with ha|ha
  · rw [ha,Finset.sum_empty,zero_pow hm.ne',map_zero]
    positivity
  let n := Nat.log L R
  have hL : 1 < L := s.two
  have hle : L^n ≤ R := Nat.pow_log_le_self _ hR.ne'
  have hlt : R < L^(n+1) := Nat.lt_pow_succ_log_self hL _
  have hn (j : ℕ) (hj : j < n + 1) : L^j ≤ R :=
    (Nat.pow_le_pow_right (by omega : 0 < L) (by omega : j ≤ n)).trans hle
  have hsub : A ⊆ cube o (3 * L^(n+1)) := by
    intro x hx
    refine mem_cube.mpr fun i => ?_
    have hi := mem_cube.mp (hA hx) i
    omega
  have hc : 1 ≤ (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  refine (sparse_cube s hm hB hW h ht ht' hc le_rfl (n+1) hn hsub).trans ?_
  have he : 0 ≤ (3-(ρ+3*θ)) * (m : ℝ) := le_trans (by norm_num) s.gain.le
  rw [pow_succ',Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  have hu := Real.rpow_le_rpow (by positivity : 0 ≤ ((L^n : ℕ) : ℝ))
    (by exact_mod_cast hle : ((L^n : ℕ) : ℝ) ≤ R) he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (L:ℝ)^((3-(ρ+3*θ))*m)))
    (by positivity : 0 ≤ C * (B * ((A.card:ℝ)^θ)^m))).trans_eq ?_
  ring

/-- All grid constants are independent of the cube, the law, and its mass. -/
theorem sparse_law [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Scale m (ρ+3*θ) L C) (hm : 0 < m) (hB : 0 ≤ B)
    (h : MarkedLaw μ w A m R ρ B) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hR : 0 < R) (hA : A ⊆ cube o (3 * R)) :
    (∫ t, (∑ x ∈ A, w x t)^m ∂μ) ≤ (C * (L:ℝ)^((3-(ρ+3*θ))*m)) *
      (B * ((A.card:ℝ)^θ)^m) * (R:ℝ)^((3-(ρ+3*θ))*m) := by
  refine le_of_tendsto (h.tendsto_moment m) (Eventually.of_forall fun n => ?_)
  exact sparse_power s hm hB (h.average_mono n) (h.rounded n) ht ht' hR hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
