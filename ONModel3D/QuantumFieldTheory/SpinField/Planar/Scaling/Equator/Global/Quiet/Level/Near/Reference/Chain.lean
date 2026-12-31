module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Prepared
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Mirror
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact change of reference on vectors prepared by a single
bounded operator. No cyclicity of the prepared vector is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter Real Set UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open NormedSpace (normalize norm_normalize)
open MirrorCap.Balance (scaled_cyclic)
open Refined.Dual (prepared_finite prepared_tendsto)
open Perturb (Twist charge)
open scoped ComplexOrder Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H} {Y : H →L[ℂ] H} {C : ℝ}

theorem bounded (hY : Y ∈ M.commutant) (hb : ‖Y‖ ≤ C) (hx : ‖Y Ω‖ = 1) :
    Prepares M Ω (Y Ω) C := by
  intro k hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have hc := (norm_nonneg _).trans hb
  have hl := log_nonneg hk'
  by_cases he : C ≤ exp k
  · exact ⟨Y,hY,hb.trans he,by rw [sub_self,norm_zero]; positivity⟩
  refine ⟨0,zero_mem _,by rw [norm_zero]; exact (exp_pos _).le,?_⟩
  rw [zero_apply,sub_zero,hx,le_div_iff₀ hk₀,one_mul]
  exact ((le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans
    (le_of_not_ge he))).trans (le_mul_of_one_le_right hc (le_add_of_nonneg_right hl))

omit [CompleteSpace H] in
theorem normalized_limit {ι : Type*} {l : Filter ι} {f : ι → H}
    (hh : Tendsto f l (𝓝 x)) (hx : ‖x‖ = 1) :
    Tendsto (fun i => normalize (f i)) l (𝓝 x) := by
  have hn := (hh.norm.inv₀ (show ‖x‖ ≠ 0 by rw [hx]; exact one_ne_zero)).smul hh
  rwa [hx,inv_one,one_smul] at hn

private theorem regular_limit (hη : ‖η‖ = 1)
    (hY : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1)
    {w : H →L[ℂ] H} (hw : w ∈ M.commutant) (he : w η = Ω) :
    Tendsto (fun t : ℝ => relative M (expect (normalize (t • Ω + Y Ω))) (expect η))
      (𝓝[>] 0) (𝓝 (relative M (expect (Y Ω)) (expect η))) := by
  have ht : Tendsto (fun t : ℝ => t • Ω + Y Ω) (𝓝[>] 0) (𝓝 (Y Ω)) := by
    simpa only [zero_smul,zero_add] using
      (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := Ω))).add_const (Y Ω))
  have hn : (1:ℝ)/2 < ‖Y Ω‖ := by rw [hx]; norm_num
  refine prepared_tendsto hη hx (normalized_limit ht hx) (A := 2*(‖w‖+‖Y*w‖)) ?_
  filter_upwards [ht.norm.eventually_const_lt hn,Ioc_mem_nhdsGT zero_lt_one] with t ht' h
  let x := t • Ω + Y Ω
  have hn' : 1/2 < ‖x‖ := ht'
  have hp : 0 < ‖x‖ := by linarith only [hn']
  let Z := ((‖x‖⁻¹:ℝ):ℂ) • ((t:ℂ) • w + Y*w)
  have hz : Z ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem
    (add_mem (M.commutant.toStarSubalgebra.smul_mem hw _) (mul_mem hY hw)) _
  have he' : Z η = normalize x := by
    unfold Z
    rw [_root_.smul_apply,add_apply,_root_.smul_apply,mul_apply_eq_comp,he,
      Complex.coe_smul,Complex.coe_smul]
    rfl
  have hu := norm_normalize (norm_ne_zero_iff.mp hp.ne')
  refine ⟨hu,?_⟩
  change Prepares M η (normalize x) _
  rw [← he']
  refine bounded hz ?_ (by rw [he']; exact hu)
  unfold Z
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  refine mul_le_mul (by rw [inv_le_iff_one_le_mul₀ hp]; linarith only [hn']) ?_
    (norm_nonneg _) zero_le_two
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg h.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {V A W : ℂ → H →L[ℂ] H}

theorem remote_chain (T : Twist h h' V A W) (hΩ : ‖Ω‖ = 1)
    (hn : ‖A (π * Complex.I) Ω‖ = 1) (hY : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1) :
    relative M (expect (Y Ω)) (expect (A (π * Complex.I) Ω)) =
      relative M (expect (Y Ω)) (expect Ω) + 2 * π * charge (V 0) (Y Ω) := by
  obtain ⟨Z,hZ,hz,hu,he⟩ := positive hY Ω
  rw [hx] at hu
  let J := modularConjugation (standard h h')
  let w := J.push (W (π * Complex.I))
  have hw : w ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact J.push_mem_image (T.back_mem _)
  have hh : w (A (π * Complex.I) Ω) = Ω := by
    rw [← T.mirror]
    change (J.push (W (π * Complex.I)) * J.push (A (π * Complex.I))) Ω = Ω
    rw [← J.push_mul,T.left,J.push_one,one_apply_eq_self]
  have h₁ := regular_limit hn hZ hu hw hh
  have h₂ := regular_limit hΩ hZ hu (one_mem M.commutant) (one_apply_eq_self Ω)
  have ht : Tendsto (fun t : ℝ => t • Ω + Z Ω) (𝓝[>] 0) (𝓝 (Z Ω)) := by
    simpa only [zero_smul,zero_add] using
      (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := Ω))).add_const (Z Ω))
  have hl := normalized_limit ht hu
  have hd := (Complex.continuous_re.tendsto _).comp
    (hl.inner (((V 0).continuous.tendsto _).comp hl))
  have hv : charge (V 0) (Z Ω) = charge (V 0) (Y Ω) :=
    congrArg Complex.re (he _ (T.orbit.mem _))
  rw [← same_relative he,← same_relative he Ω,← hv]
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.add (hd.const_mul (2*π))) ?_
  filter_upwards [self_mem_nhdsWithin,
    ht.norm.eventually_const_lt (show 0 < ‖Z Ω‖ by rw [hu]; exact zero_lt_one)] with t h₀ h₃
  let x := t • Ω + Z Ω
  have hx' : 0 < ‖x‖ := h₃
  obtain ⟨ha,hb⟩ := cyclic_add h h' hZ hz h₀
  have hi := (inv_pos.mpr hx').ne'
  have hr : Relative.Regular M Ω (normalize x) :=
    ⟨h,h',scaled_cyclic ha hi,scaled_cyclic hb hi⟩
  have hy := norm_normalize (norm_ne_zero_iff.mp hx'.ne')
  refine T.relative_chain hn hr hy (prepared_finite (A := ‖((‖x‖⁻¹:ℝ):ℂ) • ((t:ℂ) • (1 : H →L[ℂ] H) + Z)‖) hΩ hy ?_)
  let B := ((‖x‖⁻¹:ℝ):ℂ) • ((t:ℂ) • (1 : H →L[ℂ] H) + Z)
  have hB : B ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem
    (add_mem (M.commutant.toStarSubalgebra.smul_mem (one_mem _) _) hZ) _
  have he' : B Ω = normalize x := by
    unfold B
    rw [_root_.smul_apply,add_apply,_root_.smul_apply,one_apply_eq_self,Complex.coe_smul,Complex.coe_smul]
    rfl
  rw [← he']
  exact bounded hB le_rfl (by rw [he']; exact hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
