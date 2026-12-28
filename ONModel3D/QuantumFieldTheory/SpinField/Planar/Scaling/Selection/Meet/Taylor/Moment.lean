module

public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single symmetric moment of the log likelihood controls all
lower moments needed in a finite posterior expansion. The exponential
weight occurs only to the first power, including on rare reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset Filter
open scoped Topology

variable {Ω : Type*} [Fintype Ω] (q : Law Ω) (L : Ω → ℝ)

def moment (m : ℕ) := q.mean fun x => (1 + Real.exp (L x)) * |L x|^m

def normal (t : ℝ) := q.mean fun x => Real.exp (t * L x)

theorem normal_pos (t : ℝ) : 0 < normal q L t :=
  q.mean_pos fun _ => Real.exp_pos _

theorem moment_nonneg (m : ℕ) : 0 ≤ moment q L m :=
  q.mean_nonneg fun _ => by positivity

/-- Uniform estimates for any strictly positive scale imply an
integrated power estimate, even when the log likelihood vanishes. -/
theorem at_moment {m p : ℕ} {a C : ℝ} (hm : 0 < m) (hp : 0 < p)
    (h : ∀ δ > (0:ℝ), moment q L (m*p) ≤ δ^(m*p) → |a| ≤ C * δ^m) :
    |a|^p ≤ C^p * moment q L (m*p) := by
  let M := moment q L (m*p)
  have hM : 0 ≤ M := moment_nonneg _ _ _
  have hpow (z : ℝ) (hz : M < z) : |a|^p ≤ C^p * z := by
    have hz' := hM.trans_lt hz
    let δ := z ^ (((m*p:ℕ) : ℝ)⁻¹)
    have hd : 0 < δ := Real.rpow_pos_of_pos hz' _
    have he : δ^(m*p) = z := Real.rpow_inv_natCast_pow hz'.le (Nat.mul_pos hm hp).ne'
    have hb := pow_le_pow_left₀ (abs_nonneg a)
      (h δ hd (hz.le.trans_eq he.symm)) p
    rwa [mul_pow,← pow_mul,he] at hb
  exact ge_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi M))).const_mul
    (C^p)) (eventually_mem_nhdsWithin.mono fun z hz => hpow z hz)

variable {q L} {δ c t : ℝ} {m j : ℕ}

/-- Truncate at the scale δ before paying the high log moment. -/
theorem lower {W : Ω → ℝ} (hw : ∀ x, 0 ≤ W x)
    (hc : 0 ≤ c) (hW : ∀ x, W x ≤ c * (1 + Real.exp (L x)))
    (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hj : j ≤ m) :
    q.mean (fun x => W x * |L x|^j) ≤ (q.mean W + c) * δ^j := by
  apply le_of_mul_le_mul_left _ (pow_pos hδ (m-j))
  have he : δ^(m-j) * δ^j = δ^m := by rw [← pow_add,Nat.sub_add_cancel hj]
  calc
    _ ≤ q.mean fun x => W x * δ^m + c * ((1 + Real.exp (L x)) * |L x|^m) := by
      rw [← q.mean_const_mul]
      refine q.mean_mono fun x => ?_
      change δ^(m-j) * (W x * |L x|^j) ≤ _
      rw [mul_left_comm]
      rcases le_total |L x| δ with h | h
      · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (hw x)) (by positivity)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h j)
          (pow_nonneg hδ.le _)).trans_eq he
      apply le_add_of_nonneg_of_le (mul_nonneg (hw x) (by positivity))
      rw [← mul_assoc c]
      refine mul_le_mul (hW x) ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le h (m-j))
        (pow_nonneg (abs_nonneg _) _)).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hj])
    _ = q.mean W * δ^m + c * moment q L m := by
      rw [q.mean_add,q.mean_mul_const,q.mean_const_mul]
      rfl
    _ ≤ _ := by
      rw [mul_left_comm (δ^(m-j)),he,add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hc)

theorem base (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hj : j ≤ m) :
    q.mean (fun x => |L x|^j) ≤ 2 * δ^j := by
  have h := lower (W := fun _ => 1) (fun _ => zero_le_one) zero_le_one
    (fun _ => by rw [one_mul]; exact le_add_of_nonneg_right (Real.exp_pos _).le) hδ hm hj
  simpa only [one_mul,Law.mean_const,one_add_one_eq_two] using h

theorem tilted (ht : t ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hm : moment q L m ≤ δ^m) (hj : j ≤ m) :
    q.mean (fun x => (1+Real.exp (t * L x)) * |L x|^j) ≤
      (3 + normal q L t) * δ^j := by
  have he (x : Ω) : 1+Real.exp (t*L x) ≤ 2*(1+Real.exp (L x)) := by
    rcases le_total (L x) 0 with h | h
    · have ha := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 h)
      linarith only [ha,Real.exp_pos (L x)]
    have ha := Real.exp_le_exp.mpr (mul_le_of_le_one_left h ht.2)
    linarith only [ha,Real.exp_pos (L x)]
  have hu := lower (fun x => (show 0 ≤ 1+Real.exp (t*L x) by positivity))
    (by norm_num : (0:ℝ) ≤ 2) he hδ hm hj
  rw [q.mean_add,q.mean_const] at hu
  refine hu.trans_eq ?_
  unfold normal
  ring

theorem normal_lower (ht : t ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (hu : δ ≤ 1/4)
    (hm : moment q L m ≤ δ^m) (hj : 1 ≤ m) :
    1/2 ≤ normal q L t := by
  have hb := base hδ hm hj
  simp only [pow_one] at hb
  have he : q.mean (fun x => 1 - |L x|) ≤ normal q L t := by
    refine q.mean_mono fun x => le_trans ?_ (Real.add_one_le_exp (t*L x))
    have ha := neg_le_abs (t * L x)
    rw [abs_mul,abs_of_nonneg ht.1] at ha
    linarith only [ha,mul_le_of_le_one_left (abs_nonneg (L x)) ht.2]
  rw [q.mean_sub,q.mean_const] at he
  linarith only [he,hb,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
