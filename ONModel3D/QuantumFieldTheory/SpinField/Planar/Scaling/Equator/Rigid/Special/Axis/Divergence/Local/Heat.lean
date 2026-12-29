module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Smearing pays for high energies. A smeared vector is bounded by its
heat evolution at dyadic times, with any prescribed power gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Probe (Clock)
open Complex Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {S : ℕ → E →L[ℂ] E} {a : ℕ → ℝ}

/-- Heat for the time r. -/
def cool (C : ℂ → E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E := C ((r:ℂ)*I)

private theorem high (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ((r:ℂ)*I).im := by simpa using hr

theorem cool_bound (h : Clock C Ω) {r : ℝ} (hr : 0 ≤ r) (x : E) : ‖cool C r x‖ ≤ ‖x‖ :=
  ((C _).le_of_opNorm_le (h.bound (high r hr)) x).trans_eq (one_mul _)

theorem cool_add (h : Clock C Ω) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    cool C (r+s) = cool C r * cool C s := by
  rw [cool,cool,cool,← h.add (high r hr) (high s hs)]
  congr 1
  push_cast
  ring

private theorem cool_comm (h : Clock C Ω) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Commute (cool C r) (cool C s) := by
  change _ * _ = _ * _
  rw [← cool_add h hr hs,add_comm,cool_add h hs hr]

private theorem shift_im (hS : Smear C S a) (h : Clock C Ω) (j : ℕ) (x : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => S j (cool C u x)) (-(I • S (j+1) (cool C r x))) r := by
  let z : ℂ := (r:ℂ)*I
  have hz : 0 < z.im := by simpa [z] using hr
  have hd : DifferentiableAt ℂ (fun w => S j (C w x)) z :=
    (S j).differentiableAt.comp z ((h.orbit x).differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz))
  let d := deriv (fun w => S j (C w x)) z
  -- the real direction fixes the complex derivative
  have h₁ : HasDerivAt (fun u : ℝ => S j (C (z+u) x)) d 0 := by
    have hh : HasDerivAt (fun w : ℂ => S j (C w x)) d (z + ((0:ℝ):ℂ)) := by
      rw [ofReal_zero,add_zero]; exact hd.hasDerivAt
    have hc : HasDerivAt (fun u : ℝ => z + (u:ℂ)) 1 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp.const_add z
    simpa only [one_smul] using! hh.scomp (0:ℝ) hc
  have h₂ : HasDerivAt (fun u : ℝ => S j (C (z+u) x)) (-(S (j+1) (C z x))) 0 := by
    have hh := hS.shift j (C z x) 0
    rw [ofReal_zero,h.zero,one_apply_eq_self] at hh
    refine hh.congr_of_eventuallyEq (.of_forall fun u => ?_)
    dsimp only
    rw [add_comm,h.add (by simp) hz.le,mul_apply_eq_comp]
  have he : d = -(S (j+1) (C z x)) := h₁.unique h₂
  have hc : HasDerivAt (fun u : ℝ => (u:ℂ)*I) I r := by
    simpa using ((hasDerivAt_id r).ofReal_comp).mul_const I
  have hf := HasDerivAt.scomp r (h := fun u : ℝ => (u:ℂ)*I) (g₁ := fun w => S j (C w x)) hd.hasDerivAt hc
  change HasDerivAt _ (I • d) r at hf
  rw [he,smul_neg] at hf
  exact hf

private theorem one_gap (hS : Smear C S a) (h : Clock C Ω) (j : ℕ) (x : E) {r : ℝ} (hr : 0 ≤ r)
    {A : ℝ} (hA : ∀ u : ℝ, 0 < u → ‖S (j+1) (cool C u x)‖ ≤ A) :
    ‖S j (x - cool C r x)‖ ≤ r * A := by
  let F (u : ℝ) := S j (cool C u x)
  have h₀ : F 0 = S j x := by simp [F,cool,h.zero]
  have he : ‖S j (x - cool C r x)‖ = ‖F r - F 0‖ := by rw [map_sub,h₀,norm_sub_rev]
  rw [he]
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    have hs : ContinuousWithinAt (fun u : ℝ => (u:ℂ)*I) (Ici 0) 0 := by fun_prop
    exact (S j).continuous.continuousAt.comp_continuousWithinAt
      ((h.strong x _ (high 0 le_rfl)).comp (f := fun u : ℝ => (u:ℂ)*I) hs fun u hu => high u hu)
  have hl : Tendsto (fun e : ℝ => ‖F r - F e‖) (𝓝[>] 0) (𝓝 ‖F r - F 0‖) :=
    ((tendsto_const_nhds.sub (hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)))).norm
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hr'] with e hh
  have hb := norm_image_sub_le_of_norm_deriv_right_le_segment (f := F) (C := A) (a := e) (b := r)
    (f' := fun u => -(I • S (j+1) (cool C u x)))
    (fun u hu => (shift_im hS h j x (hh.1.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => (shift_im hS h j x (hh.1.trans_le hu.1)).hasDerivWithinAt)
    (fun u hu => by
      rw [norm_neg,norm_smul,norm_I,one_mul]
      exact hA u (hh.1.trans_le hu.1)) r (right_mem_Icc.mpr hh.2.le)
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA 1 one_pos)
  refine hb.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hh.1]) hA'

/-- The complement of heat. -/
def rest (C : ℂ → E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E := 1 - cool C r

private theorem gap_pow (hS : Smear C S a) (h : Clock C Ω) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    ∀ (j : ℕ) (x : E), ‖S j ((rest C r^m) x)‖ ≤ r^m * a (j+m) * ‖x‖ := by
  induction m with
  | zero =>
    intro j x
    simpa using (S j).le_of_opNorm_le (hS.bound j) x
  | succ m ih =>
    intro j x
    have hh := one_gap hS h j ((rest C r^m) x) hr (A := r^m * a (j+1+m) * ‖x‖) fun u hu => by
      have hcom : Commute (cool C u) (rest C r^m) :=
        ((Commute.one_right _).sub_right (cool_comm h hu.le hr)).pow_right m
      have he : cool C u ((rest C r^m) x) = (rest C r^m) (cool C u x) :=
        DFunLike.congr_fun hcom.eq x
      rw [he]
      exact (ih (j+1) _).trans (mul_le_mul_of_nonneg_left (cool_bound h hu.le x)
        (mul_nonneg (pow_nonneg hr m) (hS.nonneg _)))
    have he : (rest C r^(m+1)) x = (rest C r^m) x - cool C r ((rest C r^m) x) := by
      rw [pow_succ']
      rfl
    rw [he]
    refine hh.trans_eq ?_
    rw [show j+(m+1) = j+1+m by ring]
    ring

private theorem geometric (P : E →L[ℂ] E) (hP : ‖P‖ ≤ 2) (m : ℕ) :
    ‖∑ l ∈ Finset.range m, P^l‖ ≤ 2^m := by
  have hp (l : ℕ) : ‖P^l‖ ≤ 2^l := by
    induction l with
    | zero => rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ l ih =>
      rw [pow_succ,pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hP (norm_nonneg _) (by positivity))
  refine (norm_sum_le_of_le _ fun l _ => hp l).trans ?_
  have hg := geom_sum_mul (2:ℝ) m
  linarith only [hg]

private theorem unit_norm (h : Clock C Ω) {r : ℝ} (hr : 0 ≤ r) :
    ‖cool C r‖ ≤ 1 ∧ ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
  ⟨h.bound (high r hr),ContinuousLinearMap.norm_id_le⟩

private theorem step (hS : Smear C S a) (h : Clock C Ω) {r : ℝ} (hr : 0 ≤ r) (m j : ℕ) (x : E) :
    ‖S j ((rest C (2*r)^m) x) - S j ((rest C r^m) x)‖ ≤
      2^m * a (j+m) * (r^m * ‖cool C r x‖) := by
  let P := 1 + cool C r
  have hP : ‖P‖ ≤ 2 := (norm_add_le _ _).trans
    ((add_le_add (unit_norm h hr).2 (unit_norm h hr).1).trans_eq one_add_one_eq_two)
  have hf : rest C (2*r) = rest C r * P := by
    change 1 - cool C (2*r) = (1 - cool C r) * (1 + cool C r)
    rw [two_mul,cool_add h hr hr]
    noncomm_ring
  have hcom : Commute (rest C r) P := by
    change (1 - cool C r) * (1 + cool C r) = (1 + cool C r) * (1 - cool C r)
    noncomm_ring
  have he : rest C (2*r)^m - rest C r^m = rest C r^m * ((∑ l ∈ Finset.range m, P^l) * cool C r) := by
    rw [hf,hcom.mul_pow,show cool C r = P - 1 by simp [P],geom_sum_mul,mul_sub,mul_one]
  have hx : (rest C (2*r)^m) x - (rest C r^m) x =
      (rest C r^m) ((∑ l ∈ Finset.range m, P^l) (cool C r x)) := by
    rw [← sub_apply,he]
    rfl
  rw [← map_sub,hx]
  refine (gap_pow hS h hr m j _).trans ?_
  have hb := (∑ l ∈ Finset.range m, P^l).le_of_opNorm_le (geometric P hP m) (cool C r x)
  have ha := hS.nonneg (j+m)
  calc
    _ ≤ r^m * a (j+m) * (2^m * ‖cool C r x‖) := by gcongr
    _ = _ := by ring

private theorem start (hS : Smear C S a) (h : Clock C Ω) (m j : ℕ) (x : E) :
    ‖S j x - S j ((rest C 1^m) x)‖ ≤ 2^m * a j * ‖cool C 1 x‖ := by
  have hP : ‖rest C 1‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (unit_norm h zero_le_one).2 (unit_norm h zero_le_one).1).trans_eq one_add_one_eq_two)
  have he : 1 - rest C 1^m = (∑ l ∈ Finset.range m, rest C 1^l) * cool C 1 := by
    have hg := geom_sum_mul (rest C 1) m
    rw [show rest C 1 - 1 = -cool C 1 by simp [rest],mul_neg] at hg
    rw [← neg_sub,← hg,neg_neg]
  have hx : x - (rest C 1^m) x = (∑ l ∈ Finset.range m, rest C 1^l) (cool C 1 x) := by
    have := DFunLike.congr_fun he x
    exact this
  rw [← map_sub,hx]
  refine ((S j).le_of_opNorm_le (hS.bound j) _).trans ?_
  have hb := (∑ l ∈ Finset.range m, rest C 1^l).le_of_opNorm_le (geometric _ hP m) (cool C 1 x)
  calc
    _ ≤ a j * (2^m * ‖cool C 1 x‖) := mul_le_mul_of_nonneg_left hb (hS.nonneg j)
    _ = _ := by ring

/-- Heat at the dyadic times controls a smeared vector. The last term
disappears as the number of dyadic steps grows. -/
theorem heat_bound (hS : Smear C S a) (h : Clock C Ω) (m j k : ℕ) (x : E) :
    ‖S j x‖ ≤ 2^m * a j * ‖cool C 1 x‖ +
      2^m * a (j+m) * ∑ i ∈ Finset.range k, ((1/2:ℝ)^(i+1))^m * ‖cool C ((1/2:ℝ)^(i+1)) x‖ +
      ((1/2:ℝ)^k)^m * a (j+m) * ‖x‖ := by
  have hk (k : ℕ) : ‖S j ((rest C 1^m) x)‖ ≤ 2^m * a (j+m) *
      ∑ i ∈ Finset.range k, ((1/2:ℝ)^(i+1))^m * ‖cool C ((1/2:ℝ)^(i+1)) x‖ +
        ‖S j ((rest C ((1/2:ℝ)^k)^m) x)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := step hS h (r := (1/2:ℝ)^(k+1)) (by positivity) m j x
      rw [show 2*(1/2:ℝ)^(k+1) = (1/2:ℝ)^k by rw [pow_succ]; ring] at hs
      have ht := norm_le_norm_add_norm_sub' (S j ((rest C ((1/2:ℝ)^k)^m) x))
        (S j ((rest C ((1/2:ℝ)^(k+1))^m) x))
      rw [Finset.sum_range_succ,mul_add]
      linarith only [ih,hs,ht]
  have h₀ := start hS h m j x
  have h₁ := gap_pow hS h (r := (1/2:ℝ)^k) (by positivity) m j x
  have ht := norm_le_norm_add_norm_sub' (S j x) (S j ((rest C 1^m) x))
  linarith only [hk k,h₀,h₁,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
