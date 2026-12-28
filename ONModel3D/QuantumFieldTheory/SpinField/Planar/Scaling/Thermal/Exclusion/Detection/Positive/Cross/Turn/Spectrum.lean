module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Spectrum

/-! On changing the initial scale from t to 2t, the normalized
coefficient of a mode of energy e is multiplied by 2^(d-e).
Its supremum over positive scales is finite, so only d survives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber level)
open Mixing (Resolution multiplier)
open Delete.Exterior (Motion)

variable {P : Fiber} {x : P.E} {e : ℝ}

theorem pairing (v : Resolution P) (hx : x ∈ level P.heat e) (k : ℕ) :
    ⟪x,v.state k⟫_ℝ = multiplier k e * ⟪x,v.mode e⟫_ℝ := by
  have hs : HasSum (fun f => ⟪x,multiplier k f • v.mode f⟫_ℝ)
      ⟪x,v.state k⟫_ℝ := (innerSL ℝ _).hasSum (v.expansion k)
  refine (hs.unique (hasSum_single e (fun f hf => ?_))).trans (real_inner_smul_right ..)
  rw [real_inner_smul_right,Mixing.distinct hx (v.eigen f) hf.symm,mul_zero]

variable {ι : Type*} {l : Filter ι} [l.NeBot] [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {a : Circle} {ξ : ℝ → P.E} {d C : ℝ}
  {v : ∀ t : ℝ, 0 < t → Resolution P}

theorem expansion_step
    (hk : ∀ t, ∀ ht : 0 < t, ∀ k, Image A a (ξ (2^k*t)) (G.terminal (2^k*t) ((v t ht).state k)))
    (t : ℝ) (ht : 0 < t) :
    (v (2*t) (by positivity)).state 0 = (v t ht).state 1 := by
  have h₁ := hk t ht 1
  have h₂ := hk (2*t) (by positivity) 0
  rw [pow_one] at h₁
  rw [pow_zero,one_mul] at h₂
  exact G.terminal_injective (by positivity : 0 < 2*t) (h₂.unique h₁)

theorem eliminate
    (hv : ∀ t, ∀ ht : 0 < t, ‖(v t ht).state 0‖ ≤ C/t^d)
    (hk : ∀ t, ∀ ht : 0 < t, ∀ k, Image A a (ξ (2^k*t)) (G.terminal (2^k*t) ((v t ht).state k)))
    (he : e ≠ d) : (v 1 one_pos).mode e = 0 := by
  let x := (v 1 one_pos).mode e
  have hx : x ∈ level P.heat e := (v 1 one_pos).eigen e
  let f (t : ℝ) (ht : 0 < t) := t^d * |⟪x,(v t ht).state 0⟫_ℝ|
  let c := (2:ℝ)^(d-e)
  have hc : 0 < c := by unfold c; positivity
  have hs (t : ℝ) (ht : 0 < t) : f (2*t) (by positivity) = c * f t ht := by
    unfold f c
    rw [expansion_step hk t ht,pairing _ hx,pairing _ hx,multiplier,multiplier,pow_zero,
      Real.one_rpow,one_mul,pow_one,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(-e)),
      Real.mul_rpow (by norm_num) ht.le,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring
  let S := {z | ∃ t, ∃ ht : 0 < t, f t ht = z}
  have hm (t : ℝ) (ht : 0 < t) : f t ht ∈ S := ⟨t,ht,rfl⟩
  have hn : S.Nonempty := ⟨_,hm 1 one_pos⟩
  have hb : BddAbove S := by
    refine ⟨‖x‖*C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (hv t ht) (norm_nonneg x))) (Real.rpow_pos_of_pos ht d).le).trans_eq ?_
    field_simp
  have hsup : sSup S = c * sSup S := by
    apply le_antisymm
    · refine csSup_le hn ?_
      rintro _ ⟨t,ht,rfl⟩
      have h₀ := hs (t/2) (by positivity)
      simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₀
      exact h₀.trans_le (mul_le_mul_of_nonneg_left (le_csSup hb (hm _ _)) hc.le)
    rw [mul_comm,← le_div_iff₀ hc]
    refine csSup_le hn ?_
    rintro _ ⟨t,ht,rfl⟩
    rw [le_div_iff₀ hc,mul_comm,← hs t ht]
    exact le_csSup hb (hm _ _)
  have hzero : sSup S = 0 := by
    by_contra hne
    have h₁ : c = 1 := mul_right_cancel₀ hne (hsup.symm.trans (one_mul _).symm)
    exact he (sub_eq_zero.mp ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp
      (h₁.trans (Real.rpow_zero _).symm))).symm
  have hz := le_csSup hb (hm 1 one_pos)
  unfold f x at hz
  rw [hzero,Real.one_rpow,one_mul,Primary.coordinate,multiplier,pow_zero,
    Real.one_rpow,one_mul,abs_nonpos_iff,sq_eq_zero_iff,norm_eq_zero] at hz
  exact hz

theorem Expansion.level_one (h : Expansion A G a ξ d C) :
    ∃ x ∈ level P.heat d, Image A a (ξ 1) (G.terminal 1 x) := by
  choose w hw hk using h
  have hs : HasSum (w 1 one_pos).mode ((w 1 one_pos).state 0) := by
    simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using (w 1 one_pos).expansion 0
  refine ⟨(w 1 one_pos).state 0,?_,?_⟩
  · rw [hs.unique (hasSum_single d (fun _ he => eliminate hw hk he))]
    exact (w 1 one_pos).eigen _
  simpa only [pow_zero,one_mul] using hk 1 one_pos 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
