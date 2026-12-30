module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.State
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.State
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An operator with finitely many exact readings, which contracts every
vector without readings. Its slow orbits are determined by the readings,
and two-sided slow orbits are constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Real
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {I : Type*}

/-- Exact readings with positive factors, and a contraction on their
common kernel. -/
structure Columns (T : H →L[ℝ] H) (u : I → H →L[ℝ] ℝ) (a : I → ℝ) (t : ℝ) : Prop where
  read : ∀ i z, u i (T z) = a i*u i z
  positive : ∀ i, 0 < a i
  nonneg : 0 ≤ t
  contract : ∀ z, (∀ i, u i z = 0) → ‖T z‖ ≤ t*‖z‖

variable {T : H →L[ℝ] H} {u : I → H →L[ℝ] ℝ} {a : I → ℝ} {t γ : ℝ}

private theorem vanish {t γ C x : ℝ} (ht : 0 ≤ t) (hγ : t*exp γ < 1) (hx : 0 ≤ x)
    (h : ∀ k : ℕ, x ≤ C*(t*exp γ)^k) : x = 0 := by
  have h₀ : 0 ≤ t*exp γ := mul_nonneg ht (exp_pos _).le
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hγ).const_mul C
  rw [mul_zero] at h₁
  exact le_antisymm (ge_of_tendsto' h₁ h) hx

/-- A past orbit of slow growth without readings at its end vanishes. -/
theorem Columns.past (h : Columns T u a t) (hγ : t*exp γ < 1) {y : ℤ → H}
    (hy : ∀ n < 0, y (n+1) = T (y n)) {B : ℝ} (hB : ∀ n ≤ 0, ‖y n‖ ≤ B*exp (γ*n.natAbs))
    (h₀ : ∀ i, u i (y 0) = 0) : y 0 = 0 := by
  have hu (k : ℕ) (i : I) : u i (y (-(k:ℤ))) = 0 := by
    induction k with
    | zero => simpa using h₀ i
    | succ k ih =>
      have h₁ := hy (-((k+1:ℕ):ℤ)) (by omega)
      rw [show -((k+1:ℕ):ℤ)+1 = -(k:ℤ) by push_cast; ring] at h₁
      rw [h₁,h.read] at ih
      exact (mul_eq_zero.mp ih).resolve_left (h.positive i).ne'
  have hk (k : ℕ) : ‖y 0‖ ≤ t^k*‖y (-(k:ℤ))‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := hy (-((k+1:ℕ):ℤ)) (by omega)
      rw [show -((k+1:ℕ):ℤ)+1 = -(k:ℤ) by push_cast; ring] at h₁
      refine ih.trans ?_
      rw [h₁,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.contract _ (hu (k+1))) (pow_nonneg h.nonneg _)
  refine norm_eq_zero.mp (vanish h.nonneg hγ (norm_nonneg _) (C := B) fun k => (hk k).trans ?_)
  have h₁ := hB (-(k:ℤ)) (by omega)
  rw [Int.natAbs_neg,Int.natAbs_natCast] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg h.nonneg k)).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul,mul_comm γ]
  ring

private theorem slow {a γ B c : ℝ} (ha : 0 < a) (h : a < exp (-γ) ∨ exp γ < a)
    (hB : ∀ n : ℤ, |a^n*c| ≤ B*exp (γ*n.natAbs)) : c = 0 := by
  rcases h with h | h
  · have h₁ : a*exp γ < 1 := by
      have := mul_lt_mul_of_pos_right h (exp_pos γ)
      rwa [← exp_add,neg_add_cancel,exp_zero] at this
    refine abs_eq_zero.mp (vanish ha.le h₁ (abs_nonneg c) (C := B) fun k => ?_)
    have h₂ := hB (-(k:ℤ))
    rw [Int.natAbs_neg,Int.natAbs_natCast,zpow_neg,zpow_natCast,abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos ha k)),inv_mul_le_iff₀ (pow_pos ha k)] at h₂
    refine h₂.trans_eq ?_
    rw [mul_pow,← exp_natCast_mul,mul_comm γ]
    ring
  · have h₁ : a⁻¹*exp γ < 1 := by
      rw [inv_mul_lt_iff₀ ha,mul_one]
      exact h
    refine abs_eq_zero.mp (vanish (inv_pos.mpr ha).le h₁ (abs_nonneg c) (C := B) fun k => ?_)
    have h₂ := hB (k:ℤ)
    rw [Int.natAbs_natCast,zpow_natCast,abs_mul,abs_of_pos (pow_pos ha k),mul_comm,
      ← le_div_iff₀ (pow_pos ha k)] at h₂
    refine h₂.trans_eq ?_
    rw [mul_pow,← exp_natCast_mul,inv_pow,mul_comm γ,div_eq_mul_inv]
    ring

/-- Two-sided slow orbits are constant, if no factor except one is close
to one. -/
theorem Columns.still (h : Columns T u a t) (hγ₀ : 0 ≤ γ) (hγ : t*exp γ < 1)
    (ha : ∀ i, a i = 1 ∨ a i < exp (-γ) ∨ exp γ < a i) : Still T γ := by
  intro y hy hB
  obtain ⟨B,hB⟩ := hB
  have hread (i : I) (n : ℕ) (k : ℤ) : u i (y (k+n)) = a i^n*u i (y k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show k+((n+1:ℕ):ℤ) = k+n+1 by push_cast; ring,hy,h.read,ih,pow_succ]
      ring
  have hz (i : I) (n : ℤ) : u i (y n) = a i^n*u i (y 0) := by
    rcases le_total 0 n with hn | hn
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have := hread i k 0
      rwa [zero_add] at this
    · obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn)
      obtain rfl : n = -(k:ℤ) := by omega
      have h₁ := hread i k (-(k:ℤ))
      rw [neg_add_cancel] at h₁
      rw [h₁,zpow_neg,zpow_natCast,inv_mul_cancel_left₀ (pow_pos (h.positive i) k).ne']
  have hconst (i : I) (n : ℤ) : u i (y (n+1)-y n) = 0 := by
    rw [map_sub,hz i (n+1),hz i n]
    rcases ha i with h₁ | h₁
    · rw [h₁,one_zpow,one_zpow,sub_self]
    · have h₂ : u i (y 0) = 0 := by
        refine slow (B := ‖u i‖*B) (h.positive i) h₁ fun k => ?_
        rw [← hz i k,mul_assoc]
        exact ((u i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _))
      rw [h₂,mul_zero,mul_zero,sub_zero]
  have hstep (n : ℤ) : y (n+1) = y n := by
    let w (k : ℤ) := y (n+k+1)-y (n+k)
    have hw : w 0 = 0 := by
      refine h.past hγ (y := w) (B := B*exp (γ*(n.natAbs+1))+B*exp (γ*n.natAbs)) (fun k _ => ?_)
        (fun k _ => ?_) fun i => hconst i _
      · change y (n+(k+1)+1)-y (n+(k+1)) = T (y (n+k+1)-y (n+k))
        rw [map_sub,← hy,← hy]
        congr 2 <;> ring_nf
      · have hB₀ : 0 ≤ B := by
          have := (norm_nonneg _).trans (hB 0)
          simpa using this
        have hs (c : ℕ) (j : ℤ) (hj : j.natAbs ≤ k.natAbs+c) :
            ‖y j‖ ≤ B*exp (γ*c)*exp (γ*k.natAbs) := by
          refine (hB j).trans ?_
          rw [mul_assoc,← exp_add,← mul_add]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hγ₀)) hB₀
          exact_mod_cast (show j.natAbs ≤ c+k.natAbs by omega)
        have h₁ := hs (n.natAbs+1) (n+k+1) (by omega)
        have h₂ := hs n.natAbs (n+k) (by omega)
        refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
        push_cast
        ring
    have h₁ : y (n+0+1)-y (n+0) = 0 := hw
    rw [add_zero] at h₁
    exact sub_eq_zero.mp h₁
  intro n
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [hstep,ih]
  | pred k ih =>
    rw [← ih]
    have := hstep (-(k:ℤ)-1)
    rw [sub_add_cancel] at this
    exact this.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
