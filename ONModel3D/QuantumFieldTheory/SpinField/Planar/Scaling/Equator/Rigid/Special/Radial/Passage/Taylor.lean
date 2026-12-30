module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer a scalar limit across a closed interval. The high derivatives
may grow like the inverse cube of the distance to the boundary. A cubic
Taylor polynomial centered at a moving point absorbs this growth. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → E} {a b C : ℝ}

private def correction (F : ℕ → ℝ → E) (j : ℕ) (a s : ℝ) : E :=
  (a-s) • F (j+1) s + ((a-s)^2/2) • F (j+2) s + ((a-s)^3/6) • F (j+3) s

private theorem expand (j : ℕ) (a s : ℝ) (hd : ∀ i, HasDerivAt (F i) (F (i+1) s) s) :
    HasDerivAt (fun u => F j u + correction F j a u) (((a-s)^3/6) • F (j+4) s) s := by
  have h := (hasDerivAt_const s a).sub (hasDerivAt_id' s)
  have h₁ := h.smul (hd (j+1))
  have h₂ := ((h.pow 2).div_const 2).smul (hd (j+2))
  have h₃ := ((h.pow 3).div_const 6).smul (hd (j+3))
  refine ((hd j).add ((h₁.add h₂).add h₃)).congr_deriv ?_
  simp only [Pi.pow_apply,Pi.sub_apply]
  module

private theorem remainder (j : ℕ) (hb : 0 < b) (ha : a = 0 ∨ a = b)
    (hd : ∀ s ∈ Icc (0:ℝ) b, ∀ i, HasDerivAt (F i) (F (i+1) s) s)
    (hg : ∀ s ∈ Icc (0:ℝ) b, (min s (b-s))^3 * ‖F (j+4) s‖ ≤ C) :
    ‖F j a - (F j (b/2) + correction F j a (b/2))‖ ≤ C/6 * ‖a-b/2‖ := by
  have hseg (s : ℝ) (hs : s ∈ uIcc a (b/2)) : s ∈ Icc (0:ℝ) b ∧ |a-s| = min s (b-s) := by
    rcases ha with rfl | rfl
    · rw [uIcc_of_le (half_pos hb).le] at hs
      rw [zero_sub,abs_neg,abs_of_nonneg hs.1,min_eq_left (by linarith only [hs.2])]
      exact ⟨⟨hs.1,hs.2.trans (half_le_self hb.le)⟩,rfl⟩
    · rw [uIcc_of_ge (half_le_self hb.le)] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),min_eq_right (by linarith only [hs.1])]
      exact ⟨⟨(half_pos hb).le.trans hs.1,hs.2⟩,rfl⟩
  have hm (s : ℝ) (hs : s ∈ uIcc a (b/2)) :
      ‖((a-s)^3/6) • F (j+4) s‖ ≤ C/6 := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_pow,(hseg s hs).2,abs_of_pos (by norm_num : (0:ℝ)<6),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg _ (hseg s hs).1) (by norm_num)
  have h := (convex_uIcc a (b/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (expand j a s (hd _ (hseg s hs).1)).hasDerivWithinAt) hm right_mem_uIcc left_mem_uIcc
  simpa only [correction,sub_self,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_div,zero_smul,add_zero] using h

variable {ι : Type*} {l : Filter ι} {Y : ι → ℕ → ℝ → E}

/-- Only the zeroth through second derivatives can have a nonzero limit
in the interior. Boundary values at one end fix all three. -/
theorem transfer (hb : 0 < b)
    (hd : ∀ᶠ i in l, ∀ s ∈ Icc (0:ℝ) b, ∀ j, HasDerivAt (Y i j) (Y i (j+1) s) s)
    (hg : ∀ k ≥ 3, ∃ B : ι → ℝ, Tendsto B l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ s ∈ Icc (0:ℝ) b, (min s (b-s))^3 * ‖Y i k s‖ ≤ B i)
    (he : ∀ j, Tendsto (fun i => Y i j b) l (𝓝 0)) :
    ∀ j, Tendsto (fun i => Y i j 0) l (𝓝 0) := by
  have hrem (j : ℕ) {a : ℝ} (ha : a = 0 ∨ a = b) :
      Tendsto (fun i => Y i j a - (Y i j (b/2) + correction (Y i) j a (b/2))) l (𝓝 0) := by
    obtain ⟨B,hB,hg'⟩ := hg (j+4) (by omega)
    have h := (hB.div_const 6).mul_const ‖a-b/2‖
    rw [zero_div,zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hd,hg'] with i hi hi' using remainder j hb ha hi hi'
  have hcor (j : ℕ) (a : ℝ) (h : ∀ k > j, Tendsto (fun i => Y i k (b/2)) l (𝓝 0)) :
      Tendsto (fun i => correction (Y i) j a (b/2)) l (𝓝 0) := by
    have h₁ := (h (j+1) (by omega)).const_smul (a-b/2)
    have h₂ := (h (j+2) (by omega)).const_smul ((a-b/2)^2/2)
    have h₃ := (h (j+3) (by omega)).const_smul ((a-b/2)^3/6)
    simpa only [correction,smul_zero,add_zero] using (h₁.add h₂).add h₃
  have hmid : ∀ n j : ℕ, 3 ≤ j+n → Tendsto (fun i => Y i j (b/2)) l (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain ⟨B,hB,hg'⟩ := hg j (by omega)
      have h := hB.div_const ((b/2)^3)
      rw [zero_div] at h
      refine squeeze_zero_norm' ?_ h
      filter_upwards [hg'] with i hi
      have hh := hi (b/2) ⟨(half_pos hb).le,half_le_self hb.le⟩
      rw [sub_half,min_self] at hh
      rwa [le_div_iff₀ (by positivity),mul_comm]
    | succ n ih =>
      intro j hj
      have h := ((he j).sub (hrem j (Or.inr rfl))).sub (hcor j b (fun k hk => ih k (by omega)))
      simpa only [sub_zero,sub_sub_cancel,add_sub_cancel_right] using h
  intro j
  have h := (hrem j (Or.inl rfl)).add
    ((hmid 3 j (by omega)).add (hcor j 0 fun k _ => hmid 3 k (by omega)))
  simpa only [sub_add_cancel,add_zero] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
