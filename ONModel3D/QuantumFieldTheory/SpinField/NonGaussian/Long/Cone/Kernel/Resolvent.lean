module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Moment
public import Mathlib.Analysis.Analytic.Constructions

/-! The exponential integral of a law whose normalized moments are the powers of a bounded operator. It is the matrix element of the resolvent as long as the latter exists, and a uniform bound for the resolvent continues it to every positive rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {T : B →L[ℝ] B} {φ : B →L[ℝ] ℝ} {x : B} {ρ : Measure ℝ} {r s c : ℝ}

omit [CompleteSpace B] in
theorem power_tame (T : B →L[ℝ] B) (φ : B →L[ℝ] ℝ) (x : B) :
    Tame (fun j => φ ((T^j) x)) (‖T‖+1) := by
  refine ⟨‖φ‖*‖x‖,fun j => ?_⟩
  have h : ‖T^j‖ ≤ (‖T‖+1)^j := by
    rcases j.eq_zero_or_pos with rfl|hj
    · rw [pow_zero,pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' T hj).trans (by gcongr; linarith)
  calc |φ ((T^j) x)| ≤ ‖φ‖ * (‖T^j‖ * ‖x‖) :=
        (φ.le_opNorm _).trans (by gcongr; exact (T^j).le_opNorm x)
    _ ≤ ‖φ‖ * ((‖T‖+1)^j * ‖x‖) := by gcongr
    _ = _ := by ring

theorem resolvent_series (T : B →L[ℝ] B) (φ : B →L[ℝ] ℝ) (x : B) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasSum (fun j => (-s)^j * φ ((T^j) x))
      (φ (Ring.inverse (1+s•T) x)) := by
  have hc : Tendsto (fun s : ℝ => ‖(-s)•T‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => ‖(-s)•T‖ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hc.eventually_lt_const zero_lt_one] with s hs
  have hi : Ring.inverse (1+s•T) = ∑' j : ℕ, ((-s)•T)^j := by
    rw [show 1+s•T = 1-(-s)•T by rw [neg_smul,sub_neg_eq_add],NormedRing.inverse_one_sub _ hs]
    rfl
  have hh := (summable_geometric_of_norm_lt_one hs).hasSum
  rw [← hi] at hh
  have hf := (φ.comp (ContinuousLinearMap.apply ℝ B x)).hasSum hh
  refine hf.congr_fun fun j => ?_
  rw [smul_pow,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    smul_apply,map_smul,smul_eq_mul]

/-- As long as the resolvent exists down to zero, it gives the exponential integral. -/
theorem Moments.resolvent (h : Moments ρ fun j => φ ((T^j) x)) (hr : 0 ≤ r)
    (hu : ∀ s ∈ Icc 0 r, IsUnit (1+s•T)) :
    ∫ t, Real.exp (-(r*t)) ∂ρ = φ (Ring.inverse (1+r•T) x) := by
  have hC : 0 < ‖T‖+1 := by positivity
  have hm := power_tame T φ x
  have ha : AnalyticOnNhd ℝ (fun s => mgf id ρ (-s)) (Icc 0 r) := fun s hs =>
    (analyticAt_mgf (h.interior hm hC (by linarith [hs.1,inv_pos.mpr hC]))).comp
      (f := fun s : ℝ => -s) analyticAt_id.neg
  have hb : AnalyticOnNhd ℝ (fun s : ℝ => φ (Ring.inverse (1+s•T) x)) (Icc 0 r) := by
    intro s hs
    obtain ⟨u,hu⟩ := hu s hs
    have hi : AnalyticAt ℝ (fun s : ℝ => Ring.inverse (1+s•T)) s := by
      have hv := analyticAt_inverse (𝕜 := ℝ) u
      rw [hu] at hv
      exact hv.comp (f := fun s : ℝ => 1+s•T) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    exact ((φ.comp (ContinuousLinearMap.apply ℝ B x)).analyticAt _).comp hi
  have he : (fun s => mgf id ρ (-s)) =ᶠ[𝓝 0] fun s : ℝ => φ (Ring.inverse (1+s•T) x) := by
    have ht : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using tendsto_neg (0:ℝ)
    filter_upwards [ht.eventually (h.series hm hC),resolvent_series T φ x] with s h₁ h₂
    exact h₁.unique h₂
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_Icc
    (left_mem_Icc.mpr hr) he (right_mem_Icc.mpr hr)
  simpa only [mgf,id,neg_mul] using hh

/-- A bound for the resolvent that is uniform as long as it exists makes it exist for all rates. -/
theorem exists_resolvent (hb : ∀ r : ℝ, 0 ≤ r → (∀ s ∈ Icc 0 r, IsUnit (1+s•T)) →
    ‖Ring.inverse (1+r•T) * T‖ ≤ c) (hr : 0 ≤ r) : IsUnit (1+r•T) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb 0 le_rfl fun s hs => by
    rw [show s = 0 from le_antisymm hs.2 hs.1]; simp)
  let ε := (2*(c+1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hs : ∀ n : ℕ, ∀ s ∈ Icc 0 (n*ε), IsUnit (1+s•T) := by
    intro n
    induction n with
    | zero => intro s hs; rw [show s = 0 by simpa using hs]; simp
    | succ n ih =>
      intro s hs
      rcases le_total s (n*ε) with hn|hn
      · exact ih s ⟨hs.1,hn⟩
      have hu := ih (n*ε) ⟨by positivity,le_rfl⟩
      have hR := hb (n*ε) (by positivity) ih
      let S := Ring.inverse (1+(n*ε)•T) * T
      have hd : ‖(-(s-n*ε))•S‖ < 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sub_nonneg.mpr hn)]
        have h₁ : s-n*ε ≤ ε := by have := hs.2; push_cast at this; linarith
        calc (s-n*ε)*‖S‖ ≤ ε*c := mul_le_mul h₁ hR (norm_nonneg _) hε.le
          _ < 1 := by unfold ε; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
      have he : 1+s•T = (1+(n*ε)•T) * (1-(-(s-n*ε))•S) := by
        rw [neg_smul,sub_neg_eq_add,mul_add,mul_one,mul_smul_comm,← mul_assoc,
          Ring.mul_inverse_cancel _ hu,one_mul,add_assoc,← add_smul]
        congr 3
        ring
      rw [he]
      exact hu.mul (Units.oneSub _ hd).isUnit
  obtain ⟨n,hn⟩ := exists_nat_ge (r/ε)
  exact hs n r ⟨hr,(div_le_iff₀ hε).mp hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
