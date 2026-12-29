module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Response.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory NonGaussian Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Submodule ℝ E} {z : ℝ → E} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {b : ℝ → ℝ} {t₀ η β γ s₀ ℓ B C : ℝ}

variable {s t : ℕ → ℝ} {R : ℝ}

theorem scale_limit (hη : 0 < η) (hb : ∀ u ≥ t₀, 0 ≤ b u) (hB : ∀ u ≥ t₀, b u ≤ B)
    (hs : Tendsto s atTop atTop) (hpos : ∀ n, 0 < b (s n))
    (hsmall : ∀ n, error β (t n) ≤ exponential b t₀ η (t n))
    (hnear : ∀ᶠ n in atTop, |s n-t n| ≤ R)
    (hsource : ∀ n, exponential b t₀ η (t n) ≤ 2*exp (-η*|s n-t n|)*b (s n)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ r > (0:ℝ), Tendsto
      (fun n => (exponential b t₀ η (t (k n)) + error β (t (k n))) / b (s (k n)))
      atTop (𝓝 r) := by
  let a (n : ℕ) := (exponential b t₀ η (t n) + error β (t n)) / b (s n)
  have hmem : ∀ᶠ n in atTop, a n ∈ Set.Icc (exp (-η * R)) 4 := by
    filter_upwards [hs.eventually_ge_atTop t₀,hnear] with n hn hd
    constructor
    · apply (le_div_iff₀ (hpos n)).mpr
      refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hη.le))) (hpos n).le).trans ?_
      exact (le_exponential hη.le hb hB (t n) hn).trans
        (le_add_of_nonneg_right (error_pos _ _).le)
    apply (div_le_iff₀ (hpos n)).mpr
    have hw : exp (-η * |s n-t n|) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (abs_nonneg _))
    have hx := (hsource n).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right two_pos.le hw) (hpos n).le)
    linarith only [hx,hsmall n]
  obtain ⟨r,hr,k,hk,h⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  exact ⟨k,hk,r,(exp_pos _).trans_le hr.1,h⟩

theorem shift_offset {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ a in atTop, |s a - time s₀ ℓ (n a)| ≤ R) (j : ℤ) :
    ∀ᶠ a in atTop, |time s₀ ℓ (Depth.move j (n a)) - s a| ≤ R + |ℓ * j| := by
  filter_upwards [hn.eventually_ge_atTop j.natAbs,h] with a ha hu
  have hi : (Depth.move j (n a) : ℤ) = (n a : ℤ) + j := by
    unfold Depth.move
    omega
  have hr : (Depth.move j (n a) : ℝ) = (n a : ℝ) + j := by exact_mod_cast hi
  rw [show time s₀ ℓ (Depth.move j (n a)) - s a = (time s₀ ℓ (n a)-s a) + ℓ * j by
    unfold time; rw [hr]; ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_sub_comm _ _).trans_le hu) le_rfl)

theorem rescale {z : ℕ → E} {a b : ℕ → ℝ} {v : E} {r : ℝ}
    (h : Tendsto (fun n => (b n)⁻¹ • z n) atTop (𝓝 v))
    (he : Tendsto (fun n => a n / b n) atTop (𝓝 r))
    (hr : 0 < r) (hb : ∀ n, 0 < b n) :
    Tendsto (fun n => (a n)⁻¹ • z n) atTop (𝓝 (r⁻¹ • v)) := by
  refine ((he.inv₀ hr.ne').smul h).congr fun n => ?_
  rw [smul_smul,inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (hb n).ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
