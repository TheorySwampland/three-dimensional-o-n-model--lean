module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Dual
import Mathlib.Algebra.Order.Star.Real

/-! Positive families which attain the duality of the mixed norms, for the domination
of positive/dominance.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {Ω n : Type} [Fintype Ω] [Fintype n] [DecidableEq n] {p p' q q' : ℝ}

/-- The mixed norm of a random matrix. -/
def Tree.mixed (T : Tree Ω) (p q : ℝ) (X : Ω → Matrix n n ℝ) : ℝ := T.moment p fun ω => norm q (X ω)

theorem Tree.mixed_nonneg (T : Tree Ω) (p q : ℝ) (X : Ω → Matrix n n ℝ) : 0 ≤ T.mixed p q X :=
  T.moment_nonneg p _

theorem Tree.mixed_zero (T : Tree Ω) (hp : 0 < p) (hq : 1 < q) :
    T.mixed p q (fun _ => (0 : Matrix n n ℝ)) = 0 := by
  simp only [Tree.mixed, norm_zero hq, T.moment_zero hp]

theorem Tree.mixed_smul (T : Tree Ω) (hp : 0 < p) (hq : 1 < q) (c : ℝ) (X : Ω → Matrix n n ℝ) :
    T.mixed p q (fun ω => c • X ω) = |c| * T.mixed p q X := by
  have h := T.moment_smul hp |c| fun ω => norm q (X ω)
  rw [abs_abs] at h
  simp only [Tree.mixed, norm_smul hq, h]

theorem Tree.mixed_add_le (T : Tree Ω) (hp : 1 ≤ p) (hq : 1 < q) (X Y : Ω → Matrix n n ℝ) :
    T.mixed p q (fun ω => X ω + Y ω) ≤ T.mixed p q X + T.mixed p q Y := by
  refine (Tree.moment_mono (by linarith) fun ω => ?_).trans (T.moment_add_le hp _ _)
  rw [abs_of_nonneg (norm_nonneg q _),
    abs_of_nonneg (add_nonneg (norm_nonneg q _) (norm_nonneg q _))]
  exact norm_add_le hq _ _

theorem Tree.mixed_mono (T : Tree Ω) (hp : 0 ≤ p) (hq : 1 ≤ q) {X Y : Ω → Matrix n n ℝ}
    (hX : ∀ ω, (X ω).PosSemidef) (h : ∀ ω, Below (X ω) (Y ω)) :
    T.mixed p q X ≤ T.mixed p q Y := by
  refine Tree.moment_mono hp fun ω => ?_
  rw [abs_of_nonneg (norm_nonneg q _), abs_of_nonneg (norm_nonneg q _)]
  exact norm_mono hq (hX ω) (h ω)

/-- Hölder's inequality for the mixed norms. -/
theorem Tree.mean_trace_le (T : Tree Ω) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    {X : Ω → Matrix n n ℝ} (hX : ∀ ω, (X ω).PosSemidef) (Y : Ω → Matrix n n ℝ) :
    T.mean (fun ω => trace (X ω * Y ω)) ≤ T.mixed p q X * T.mixed p' q' Y := by
  refine (Tree.mean_mono fun ω => ?_).trans (T.mean_mul_le hp _ _)
  have h := (le_abs_self _).trans (abs_trace_le hq (X ω) (Y ω))
  rwa [posSemidef_transpose (hX ω)] at h

/-- The duality is attained at a positive family. -/
theorem Tree.exists_mixed_dual (T : Tree Ω) (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    {X : Ω → Matrix n n ℝ} (hX : ∀ ω, (X ω).PosSemidef) : ∃ C : Ω → Matrix n n ℝ,
    (∀ ω, (C ω).PosSemidef) ∧ T.mixed p q C ≤ 1 ∧
      T.mean (fun ω => trace (C ω * X ω)) = T.mixed p' q' X := by
  set y := T.mixed p' q' X with hy
  rcases (T.mixed_nonneg p' q' X).eq_or_lt with h0 | h0
  · refine ⟨fun _ => 0, fun _ => PosSemidef.zero, ?_, ?_⟩
    · rw [T.mixed_zero hp.pos hq.lt]; exact zero_le_one
    · simp only [Matrix.zero_mul, trace_zero, T.mean_const, hy]; exact h0
  let N : Ω → ℝ := fun ω => norm q' (X ω)
  have hN (ω : Ω) : 0 ≤ N ω := norm_nonneg q' _
  let Λ : Ω → Matrix n n ℝ := fun ω => N ω ^ (p'-q') • power (hX ω) (q'-1)
  have hc : 0 ≤ y ^ (1-p') := Real.rpow_nonneg h0.le _
  have hm {a b : ℝ} (hb : b ≠ 0) (hab : p' - q' + a = b) (ω : Ω) (ha : a ≠ 0) :
      N ω ^ (p'-q') * N ω ^ a = N ω ^ b := by
    rcases (hN ω).eq_or_lt with h1 | h1
    · rw [← h1, Real.zero_rpow hb, Real.zero_rpow ha, mul_zero]
    · rw [← Real.rpow_add h1, hab]
  have hΛ (ω : Ω) : norm q (Λ ω) = N ω ^ (p'-1) := by
    rw [norm_smul hq.lt, abs_of_nonneg (Real.rpow_nonneg (hN ω) _),
      norm_power (hX ω) hq.symm.lt.le hq.lt.le hq.symm.sub_one_mul_conj]
    exact hm hp.symm.sub_one_ne_zero (by ring) ω hq.symm.sub_one_ne_zero
  have h1 : T.mixed p q Λ = y ^ (p'-1) := by
    have h2 := T.moment_pow hp.pos hp.symm.sub_one_pos N
    simp only [abs_of_nonneg (hN _), hp.symm.sub_one_mul_conj] at h2
    simp only [Tree.mixed, hΛ, h2, hy, N]
  have h2 (ω : Ω) : trace (Λ ω * X ω) = |N ω| ^ p' := by
    rw [Matrix.smul_mul, trace_smul, trace_power_mul (hX ω) hq.symm.lt.le, smul_eq_mul,
      abs_of_nonneg (hN ω)]
    exact hm hp.symm.ne_zero (by ring) ω hq.symm.ne_zero
  refine ⟨fun ω => y ^ (1-p') • Λ ω, fun ω => smul_posSemidef (smul_posSemidef
    (power_posSemidef (hX ω) _) (Real.rpow_nonneg (hN ω) _)) hc, ?_, ?_⟩
  · rw [T.mixed_smul hp.pos hq.lt, h1, abs_of_nonneg hc, ← Real.rpow_add h0]
    simp
  · simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, h2, T.mean_mul]
    rw [← T.moment_rpow hp.symm.pos N]
    change y ^ (1-p') * y ^ p' = y
    rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
