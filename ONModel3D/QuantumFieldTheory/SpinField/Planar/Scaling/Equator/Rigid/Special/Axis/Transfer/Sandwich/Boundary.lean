module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Taylor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common interior power bounds yield a common modulus at the right boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Finset Set
open Projection.Entire.Energy.Insertion (jet jet_deriv jet_self weight)
open scoped Topology

private theorem taylor_bound {f : ℕ → ℝ → ℂ} {M : ℕ → ℝ} {k : ℕ} {a t : ℝ}
    (ha : a ≤ (k:ℝ)) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hder : ∀ j s, 0 < s → HasDerivAt (f j) (f (j+1) s) s)
    (hb : ∀ j s, 0 < s → s ≤ 1 → ‖f j s‖ ≤ M j * s^(-a)) :
    ‖f 0 t‖ ≤ (∑ j ∈ range (k+1), M j / (j.factorial:ℝ)) + M (k+1) / (k.factorial:ℝ) := by
  let C := M (k+1) / (k.factorial:ℝ)
  have hM (j : ℕ) : ‖f j 1‖ ≤ M j := by
    simpa only [Real.one_rpow,mul_one] using hb j 1 one_pos le_rfl
  have hC : 0 ≤ C := div_nonneg ((norm_nonneg _).trans (hM _)) (by positivity)
  have hjet (s : ℝ) (hs : t ≤ s) :
      HasDerivAt (jet f k t) (weight k t s • f (k+1) s) s :=
    jet_deriv fun j _ => hder j s (ht.trans_le hs)
  have hd (s : ℝ) (hs : s ∈ Ico t 1) : ‖weight k t s • f (k+1) s‖ ≤ C := by
    have hs₀ := ht.trans_le hs.1
    have habs : |t-s| ≤ s := by rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]; linarith only [ht]
    have hfac : 0 < (k.factorial:ℝ) := by positivity
    calc
      _ = (|t-s|^k / (k.factorial:ℝ)) * ‖f (k+1) s‖ := by
        simp only [weight,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hfac]
      _ ≤ (s^k / (k.factorial:ℝ)) * (M (k+1) * s^(-a)) :=
        mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs _) hfac.le)
          (hb (k+1) s hs₀ hs.2.le) (norm_nonneg _) (by positivity)
      _ = C * s^((k:ℝ)-a) := by
        rw [sub_eq_add_neg,Real.rpow_add hs₀,Real.rpow_natCast]
        dsimp only [C]
        ring
      _ ≤ C := mul_le_of_le_one_right hC ((Real.rpow_le_rpow hs₀.le hs.2.le
        (sub_nonneg.mpr ha)).trans_eq (Real.one_rpow _))
  have hdiff : ‖jet f k t t - jet f k t 1‖ ≤ C := by
    rw [norm_sub_rev]
    refine (norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hjet s hs.1).hasDerivWithinAt) hd 1 (right_mem_Icc.mpr ht₁)).trans ?_
    exact mul_le_of_le_one_right hC (sub_le_self _ ht.le)
  have h1 : ‖jet f k t 1‖ ≤ ∑ j ∈ range (k+1), M j / (j.factorial:ℝ) := by
    have habs : |t-1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr ht₁)]; linarith only [ht]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have hfac : 0 < (j.factorial:ℝ) := by positivity
    have hw : |t-1|^j / (j.factorial:ℝ) ≤ 1 / (j.factorial:ℝ) :=
      div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) habs j).trans_eq (one_pow j)) hfac.le
    simp only [weight,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hfac]
    exact (mul_le_mul hw (hM j) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    ‖f 0 t‖ = ‖(jet f k t t - jet f k t 1) + jet f k t 1‖ := by
      rw [sub_add_cancel,jet_self]
    _ ≤ _ := (norm_add_le _ _).trans (by simpa only [add_comm] using add_le_add hdiff h1)

variable {f : ℕ → ℕ → ℝ → ℂ} {a : ℝ} {b : ℕ → ℂ}

theorem boundary_modulus
    (hder : ∀ n j t, 0 < t → HasDerivAt (f n j) (f n (j+1) t) t)
    (hb : ∀ j, ∃ M : ℝ, ∀ n t, 0 < t → t ≤ 1 → ‖f n j t‖ ≤ M * t^(-a))
    (h0 : ∀ n, Tendsto (f n 0) (𝓝[>] 0) (𝓝 (b n))) :
    ∃ C ≥ (0:ℝ), ∀ n t, 0 < t → t ≤ 1 → ‖f n 0 t - b n‖ ≤ C*t := by
  choose M hM using hb
  obtain ⟨k,hk⟩ := exists_nat_gt a
  let C := (∑ j ∈ range (k+1), M (j+1) / (j.factorial:ℝ)) + M (k+2) / (k.factorial:ℝ)
  have hC (n : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) : ‖f n 1 t‖ ≤ C :=
    taylor_bound (f := fun j => f n (j+1)) (M := fun j => M (j+1)) hk.le ht ht₁
      (fun j s hs => hder n (j+1) s hs) (fun j s => hM (j+1) n s)
  refine ⟨C,(norm_nonneg _).trans (hC 0 1 one_pos le_rfl),fun n t ht ht₁ => ?_⟩
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hright : Tendsto (fun s : ℝ => C*(t-s)) (𝓝[>] 0) (𝓝 (C*t)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hid).const_mul C
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (h0 n)).norm hright ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (hder n 0 u (hs.1.trans_le hu.1)).hasDerivWithinAt)
    (fun u hu => hC n u (hs.1.trans_le hu.1) (hu.2.le.trans ht₁)) t (right_mem_Icc.mpr hs.2.le)

/-- Convergence at positive depths passes to their right boundary values. -/
theorem boundary_tendsto
    (hder : ∀ n j t, 0 < t → HasDerivAt (f n j) (f n (j+1) t) t)
    (hb : ∀ j, ∃ M : ℝ, ∀ n t, 0 < t → t ≤ 1 → ‖f n j t‖ ≤ M * t^(-a))
    (h0 : ∀ n, Tendsto (f n 0) (𝓝[>] 0) (𝓝 (b n)))
    {g : ℝ → ℂ} {c : ℂ} (hpos : ∀ t > (0:ℝ), Tendsto (fun n => f n 0 t) atTop (𝓝 (g t)))
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 c)) : Tendsto b atTop (𝓝 c) := by
  obtain ⟨C,hC,hbound⟩ := boundary_modulus hder hb h0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₃ : 0 < ε/3 := by positivity
  have hC' : 0 < C+1 := by positivity
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min 1 (ε/3/(C+1))) :=
    Ioo_mem_nhdsGT (lt_min one_pos (div_pos h₃ hC'))
  obtain ⟨t,ht,hgt⟩ := (hsmall.and (Metric.tendsto_nhds.mp hlim _ h₃)).exists
  have ht₁ := (lt_min_iff.mp ht.2).1.le
  have hCt : C*t < ε/3 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1.le).trans_lt
      ((lt_div_iff₀ hC').mp (lt_min_iff.mp ht.2).2)
  filter_upwards [Metric.tendsto_nhds.mp (hpos t ht.1) _ h₃] with n hn
  have hbn : dist (b n) (f n 0 t) ≤ C*t := by
    rw [dist_comm,dist_eq_norm]
    exact hbound n t ht.1 ht₁
  have h₁ := dist_triangle (b n) (f n 0 t) c
  have h₂ := dist_triangle (f n 0 t) (g t) c
  linarith only [hbn,hCt,hgt,hn,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
