module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Basis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.State
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive symmetric step with a gap about one eigenvalue has no
other two-sided orbit of slow growth. All eigenvectors are tested in
one Hilbert space, including those of the growing low energies. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Real Module.End
open Threshold.Transport.Cut (Heat Acts)
open scoped RealInnerProductSpace Topology

private theorem forward {f : ℤ → ℝ} {B c γ : ℝ} (hγ : 0 ≤ γ) (hc : 0 < c)
    (hf : ∀ n, |f n| ≤ B*exp (γ*n.natAbs)) (hs : ∀ n, f (n+1) = c*f n) {m : ℤ} (hm : f m ≠ 0) :
    c ≤ exp γ := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (Real.exp_pos _)
  have hi (n : ℕ) : f (m+n) = c^n*f m := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,hs,ih,pow_succ]; ring
  have hb (n : ℕ) : (c*exp (-γ))^n*|f m| ≤ B*exp (γ*m.natAbs) := by
    have h₁ := hf (m+n)
    rw [hi,abs_mul,abs_of_pos (pow_pos hc n)] at h₁
    have h₂ : ((m+n).natAbs:ℝ) ≤ m.natAbs+n := by
      exact_mod_cast (show (m+(n:ℤ)).natAbs ≤ m.natAbs+n by omega)
    calc
      _ = c^n*|f m| *exp (-(γ*n)) := by
        rw [mul_pow,← Real.exp_natCast_mul,show (n:ℝ)*-γ = -(γ*n) by ring]
        ring
      _ ≤ B*exp (γ*(m.natAbs+n))*exp (-(γ*n)) := mul_le_mul_of_nonneg_right
        (h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h₂ hγ)) hB)) (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
  by_contra! hlt
  have hone : 1 < c*exp (-γ) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (one_lt_div (Real.exp_pos _)).mpr hlt
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hone).atTop_mul_const
    (abs_pos.mpr hm)).eventually_gt_atTop (B*exp (γ*m.natAbs))).exists
  exact (hb n).not_gt hn

private theorem between {f : ℤ → ℝ} {B c γ : ℝ} (hγ : 0 ≤ γ) (hc : 0 < c)
    (hf : ∀ n, |f n| ≤ B*exp (γ*n.natAbs)) (hs : ∀ n, f (n+1) = c*f n) {m : ℤ} (hm : f m ≠ 0) :
    exp (-γ) ≤ c ∧ c ≤ exp γ := by
  refine ⟨?_,forward hγ hc hf hs hm⟩
  have h := forward (f := fun n => f (-n)) (m := -m) (c := c⁻¹) hγ (inv_pos.mpr hc)
    (fun n => by simpa only [Int.natAbs_neg] using hf (-n)) (fun n => by
      have he := hs (-(n+1))
      rw [show -(n+1)+1 = -n by ring] at he
      rw [he,inv_mul_cancel_left₀ hc.ne']) (by simpa only [neg_neg] using hm)
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hc h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}

theorem Still.of_gap (hT : Heat T) (hpos : ∀ v, 0 ≤ ⟪T v,v⟫) {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ)
    (hg : ∀ e, a*exp (-γ) ≤ e → e ≤ a*exp γ → ∀ v : H, T v = e • v → v ≠ 0 → e = a) :
    Still (a⁻¹ • T) γ := by
  intro y hy ⟨B,hB⟩
  have hstep (m : ℤ) : y (m+1) = y m := by
    have hacts : Acts T (fun _ => 0) (0:H) (y (m+1)-y m) := by
      intro e v hv
      have he : T v = e • v := mem_eigenspace_iff.mp hv
      let f (n : ℤ) := ⟪y n,v⟫
      have hf (n : ℤ) : f (n+1) = a⁻¹*e*f n := by
        change ⟪y (n+1),v⟫ = a⁻¹*e*⟪y n,v⟫
        rw [hy]
        change ⟪a⁻¹ • T (y n),v⟫ = _
        rw [real_inner_smul_left,show ⟪T (y n),v⟫ = ⟪y n,T v⟫ from hT.symmetric _ _,he,
          real_inner_smul_right]
        ring
      rw [inner_sub_left,zero_mul]
      change f (m+1)-f m = 0
      by_cases hm : f m = 0
      · rw [hf,hm,mul_zero,sub_zero]
      have hv' : v ≠ 0 := by rintro rfl; exact hm (inner_zero_right _)
      have hp := hpos v
      rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq] at hp
      have h₀ := nonneg_of_mul_nonneg_left hp (sq_pos_of_pos (norm_pos_iff.mpr hv'))
      have he₀ : 0 < e := h₀.lt_of_ne fun h => hm (by
        have := hf (m-1)
        rwa [sub_add_cancel,← h,mul_zero,zero_mul] at this)
      obtain ⟨h₁,h₂⟩ := between (f := f) (B := B*‖v‖) (c := a⁻¹*e) hγ (by positivity)
        (fun n => (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hB n)
          (norm_nonneg _)).trans_eq (by ring))) hf hm
      have h₃ := hg e ((le_inv_mul_iff₀ ha).mp h₁) ((inv_mul_le_iff₀ ha).mp h₂) v he hv'
      rw [hf,h₃,inv_mul_cancel₀ ha.ne',one_mul,sub_self]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa only [zero_mul] using hacts.norm_le hT le_rfl (fun _ _ => (abs_zero).le)))
  intro n
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (hstep n).trans ih
  | pred n ih =>
    have := hstep (-n-1)
    rw [sub_add_cancel] at this
    exact this.symm.trans ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
