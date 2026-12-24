module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Variation

/-! The full quadratic form is the infimum over visible gradients of the
conditional form with a shifted vector plus the conditioned remainder,
uniform-phase-diagram/arm/lift.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory MvPolynomial LeeYang PhaseDiagram Projection
open Plane (magnet split)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B ψ : Poly I N}

/-- The form of the square of the mean minus the second moment in the full system. -/
def full (a b : Fin N) (W : (I → Spin N) → ℝ) (x : I → ℝ) : ℝ :=
  (∑ i, x i * mean W (fun σ => (σ i).val a)) ^ 2 -
    ∑ i, ∑ j, x i * x j *
      mean W (fun σ => (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b)

theorem mass_one (S : Poly I N) : mass S 1 = partition (ev S) := by
  rw [mass_apply]
  simp only [ContinuousMap.one_apply, one_mul]
  rfl

theorem mass_condition_one (hab : a ≠ b) (S p : Poly I N) :
    mass S (condition hab S (evC p)) = partition (ev S) * mean (ev S) (ev p) := by
  have h := mass_condition hab S (one_mem (visible I a b)) p
  rw [map_one, mul_one, mul_one] at h
  rw [h, mean_eq, mul_div_cancel₀ _ (LeeYang.partition_pos (continuous_ev S)).ne']

/-- The completed square removes the fluctuation of the conditional magnetization. -/
theorem mass_full (hab : a ≠ b) (S : Poly I N) (x : I → ℝ) :
    mass S (crossC hab S (fun i => C (x i)) (fun i => C (x i))) -
        mass S ((∑ j, x j • magnetC hab S j - ContinuousMap.const _
          (∑ j, x j * mean (ev S) (ev (X (j, a))))) ^ 2) =
      partition (ev S) * full a b (ev S) x := by
  let c := ∑ j, x j * mean (ev S) (ev (X (j, a)))
  let T := ∑ j, x j • magnetC hab S j
  have h1 : crossC hab S (fun i => C (x i)) (fun i => C (x i)) =
      T ^ 2 - ∑ i, ∑ j, (x i * x j) • splitC hab S i j := by
    simp only [T, crossC]
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ContinuousMap.ext fun σ => ?_
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      evC_apply, ev_C, smul_eq_mul]
    ring
  have h2 : (T - ContinuousMap.const _ c) ^ 2 = T ^ 2 - (2 * c) • T + c ^ 2 • 1 := by
    refine ContinuousMap.ext fun σ => ?_
    simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.const_apply, ContinuousMap.one_apply, smul_eq_mul]
    ring
  have h3 : mass S T = partition (ev S) * c := by
    simp only [T, c, mass_sum, map_smul, smul_eq_mul, Finset.mul_sum, magnetC,
      mass_condition_one]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : full a b (ev S) x = c ^ 2 - ∑ i, ∑ j, x i * x j * mean (ev S) (ev (pairing a b i j)) := by
    have e1 (i : I) : (ev (X (i, a)) : (I → Spin N) → ℝ) = fun σ => (σ i).val a :=
      funext fun σ => ev_X _ σ
    have e2 (i j : I) : ev (pairing a b i j) = fun σ : I → Spin N =>
        (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b := funext fun σ => by
      rw [pairing, ev_sub, ev_mul, ev_mul]
      simp only [ev_X]
    simp only [full, c, e1, e2]
  change mass S _ - mass S ((T - ContinuousMap.const _ c) ^ 2) = _
  rw [h1, h2, h4, mass_add, mass_sub, mass_sub, map_smul, map_smul, h3, mass_one, mass_sum]
  simp only [mass_sum, map_smul, splitC, mass_condition_one, smul_eq_mul, mul_sub, Finset.mul_sum]
  have h5 : ∑ i, ∑ j, x i * x j * (partition (ev S) * mean (ev S) (ev (pairing a b i j))) =
      ∑ i, ∑ j, partition (ev S) * (x i * x j * mean (ev S) (ev (pairing a b i j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h5]
  ring

variable [DecidableEq I]

/-- The two terms inside the infimum. -/
def trial (hab : a ≠ b) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B : Poly I N) (x : I → ℝ)
    (ψ : Poly I N) : ℝ :=
  mass (act a u v J h B) (crossC hab (act a u v J h B)
      ((fun i => C (x i)) + shift a b u v J B ψ) ((fun i => C (x i)) + shift a b u v J B ψ)) +
    mass (act a u v J h B) (rest hab u v J h B ψ)

theorem full_le_trial (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b)
    (x : I → ℝ) : partition (ev (act a u v J h B)) * full a b (ev (act a u v J h B)) x ≤
      trial hab u v J h B x ψ := by
  rw [trial, mass_variation hab hB hψ x (∑ j, x j * mean (ev (act a u v J h B)) (ev (X (j, a)))),
    mass_full hab]
  refine le_add_of_nonneg_right ?_
  rw [mass_apply]
  exact integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- The lower bound is attained up to an arbitrarily small error. -/
theorem exists_trial (hab : a ≠ b) (hB : B ∈ visible I a b)
    (hS : Coercive a b (act a u v J h B)) (x : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ visible I a b, trial hab u v J h B x ψ <
      partition (ev (act a u v J h B)) * full a b (ev (act a u v J h B)) x + ε := by
  let S := act a u v J h B
  let c := ∑ j, x j * mean (ev S) (ev (X (j, a)))
  let G := ∑ j, x j • magnetC hab S j - ContinuousMap.const (I → Spin N) c
  have hv : Plane.Visible hab G := fun σ y => by
    simp only [G, ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, magnetC]
    exact congrArg (· - c) (Finset.sum_congr rfl fun j _ =>
      congrArg _ (visible_condition hab S _ σ y))
  have h0 : mass S G = 0 := by
    have hc : (ContinuousMap.const (I → Spin N) c) = c • 1 :=
      ContinuousMap.ext fun σ => (mul_one c).symm
    rw [mass_sub, hc, map_smul, mass_one, mass_sum]
    simp only [map_smul, magnetC, mass_condition_one, c, smul_eq_mul, Finset.sum_mul]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => by ring)
  obtain ⟨ψ, hψ, he⟩ := exists_flux hab hS hv h0 hε
  refine ⟨ψ, hψ, ?_⟩
  rw [trial, mass_variation hab hB hψ x c, mass_full hab]
  exact add_lt_add_of_le_of_lt le_rfl he

/-- The variational formula for the full form. -/
theorem isGLB_trial (hab : a ≠ b) (hB : B ∈ visible I a b)
    (hS : Coercive a b (act a u v J h B)) (x : I → ℝ) :
    IsGLB (trial hab u v J h B x '' {ψ | ψ ∈ visible I a b})
      (partition (ev (act a u v J h B)) * full a b (ev (act a u v J h B)) x) := by
  refine ⟨?_, fun r hr => le_of_forall_pos_lt_add fun ε hε => ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact full_le_trial hab hB hψ x
  · obtain ⟨ψ, hψ, ht⟩ := exists_trial hab hB hS x hε
    exact (hr ⟨ψ, hψ, rfl⟩).trans_lt ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
