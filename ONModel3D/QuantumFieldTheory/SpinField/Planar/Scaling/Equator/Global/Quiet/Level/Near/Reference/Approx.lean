module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Prepare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior preparations approximate a vector in relative entropy
as well as in norm. This passes the Gibbs inequality to the test
vector, without a separating hypothesis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter Real Set UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open NormedSpace (normalize norm_normalize)
open Perturb (Twist charge)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x : H} {C : ℝ}

private theorem monotone_error {k n : ℝ} (hk : 1 ≤ k) (hn : k ≤ n) (hC : 0 ≤ C) :
    C*(1+log n)/n ≤ C*(1+log k)/k := by
  have hk' := zero_lt_one.trans_le hk
  have hn' := hk'.trans_le hn
  have hl := log_le_sub_one_of_pos (div_pos hn' hk')
  rw [log_div hn'.ne' hk'.ne',le_sub_iff_add_le,le_div_iff₀ hk'] at hl
  rw [mul_div_assoc,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hn' hk').mpr ?_) hC
  linarith only [hl,mul_le_mul_of_nonneg_right hn (log_nonneg hk)]

private theorem tends_error (C : ℝ) :
    Tendsto (fun n : ℕ => C * (1 + log n) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hu : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [zero_add,mul_zero,Function.comp_def,← add_div,← mul_div_assoc] using
    (((hu.add hl).const_mul C).comp tendsto_natCast_atTop_atTop)

theorem exterior_limit (hp : Prepares M Ω x C) (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) :
    ∃ y : ℕ → H, Tendsto y atTop (𝓝 x) ∧
      Tendsto (fun n => relative M (expect (y n)) (expect Ω)) atTop
        (𝓝 (relative M (expect x) (expect Ω))) ∧
      ∀ᶠ n in atTop, ‖y n‖ = 1 ∧ ∃ Y ∈ M.commutant, Y Ω = y n := by
  have hc := abs_nonneg C
  have h := hp.mono le_rfl (le_abs_self C)
  let f (n : ℕ) := |C| *(1+log n)/n
  choose Y hY hn he using fun n : ℕ => h (n+1) (Nat.succ_pos _)
  let v (n : ℕ) := Y n Ω
  have hv : Tendsto v atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tends_error |C|).comp (tendsto_add_atTop_nat 1)) (fun _ => dist_nonneg)
      fun n => by rw [dist_comm,dist_eq_norm]; exact he n
  let y := fun n => normalize (v n)
  have hy : Tendsto y atTop (𝓝 x) := normalized_limit hv hx
  have ho : ∀ᶠ n in atTop, ‖y n‖ = 1 ∧ Prepares M Ω (y n) (8 + 2*abs (4*|C|)) ∧
      ∃ Z ∈ M.commutant, Z Ω = y n := by
    filter_upwards [hv.norm.eventually_const_lt (show (1:ℝ)/2 < ‖x‖ by rw [hx]; norm_num)]
      with n h₀
    have h₁ : 0 < ‖v n‖ := by linarith only [h₀]
    have h₂ : ‖v n‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h₁]; linarith only [h₀]
    let Z (j : ℕ) := ((‖v n‖⁻¹:ℝ):ℂ) • Y j
    have hz (j) : Z j ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem (hY j) _
    have hb (j) : ‖Z j‖ ≤ 2*exp ((j+1:ℕ):ℝ) := by
      unfold Z
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr h₁).le]
      exact mul_le_mul h₂ (hn _) (norm_nonneg _) zero_le_two
    have hz' (j) : Z j Ω = ‖v n‖⁻¹ • v j := by
      unfold Z
      rw [_root_.smul_apply,Complex.coe_smul]
    have hu : ‖y n‖ = 1 := norm_normalize (norm_ne_zero_iff.mp h₁.ne')
    refine ⟨hu,MirrorCap.Balance.shifted (a := 4*|C|) hu ?_,Z n,hz n,hz' n⟩
    rintro (_|j) hk
    · omega
    have hbound (i : ℕ) (hij : i ≤ j) : ‖Z i‖ ≤ 16*exp ((j+1:ℕ):ℝ) :=
      (hb i).trans (mul_le_mul (by norm_num) (exp_le_exp.mpr (by exact_mod_cast Nat.succ_le_succ hij))
        (exp_pos _).le (by norm_num))
    rcases le_total n j with hj|hj
    · refine ⟨Z n,hz n,hbound n hj,?_⟩
      rw [hz' n,show y n = ‖v n‖⁻¹ • v n from rfl,sub_self,norm_zero]
      have hl := log_nonneg (show 1 ≤ ((j+1:ℕ):ℝ) by exact_mod_cast hk)
      positivity
    refine ⟨Z j,hz j,hbound j le_rfl,?_⟩
    have hs : ‖v n-v j‖ ≤ f (j+1)+f (j+1) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add ?_ (he j))
      rw [norm_sub_rev]
      exact (he n).trans (monotone_error (by exact_mod_cast hk)
        (by exact_mod_cast Nat.succ_le_succ hj) hc)
    rw [hz' j,show y n = ‖v n‖⁻¹ • v n from rfl,← smul_sub,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr h₁).le]
    exact (mul_le_mul h₂ hs (norm_nonneg _) zero_le_two).trans_eq (by unfold f; ring)
  exact ⟨y,hy,Refined.Dual.prepared_tendsto hΩ hx hy (ho.mono fun _ hn => ⟨hn.1,hn.2.1⟩),
    ho.mono fun _ hn => ⟨hn.1,hn.2.2⟩⟩

variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {V A W : ℂ → H →L[ℂ] H}

theorem gibbs (T : Twist h h' V A W) (hΩ : ‖Ω‖ = 1)
    (hn : ‖A (π * Complex.I) Ω‖ = 1) (hp : Prepares M Ω x C) (hx : ‖x‖ = 1) :
    0 ≤ relative M (expect x) (expect Ω) + 2*π*charge (V 0) x := by
  obtain ⟨y,hy,hr,he⟩ := exterior_limit hp hx hΩ
  have hc : Tendsto (fun n => charge (V 0) (y n)) atTop (𝓝 (charge (V 0) x)) :=
    (Complex.continuous_re.tendsto _).comp (hy.inner (((V 0).continuous.tendsto x).comp hy))
  refine ge_of_tendsto (hr.add (hc.const_mul (2*π))) ?_
  filter_upwards [he] with n hn'
  obtain ⟨hh,Y,hY,hv⟩ := hn'
  rw [← hv] at hh ⊢
  rw [← remote_chain T hΩ hn hY hh]
  exact Relative.relative_nonneg M hh hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
