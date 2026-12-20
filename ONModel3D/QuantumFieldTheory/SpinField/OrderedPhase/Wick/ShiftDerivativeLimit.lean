module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
import NonzeroQFT.EuclideanTranslationTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

/-! The translation remainder in a Schwartz seminorm is controlled by
translations of the next derivative. Continuity in the Schwartz topology
therefore controls all continuous scalar readings at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)
open LineDeriv
open scoped Topology

theorem continuous_real_shift (g : RealTest) :
    Continuous (fun a : Point 2 => g.compSubConstCLM ℝ (-a)) := by
  let L : SchwartzMap (Point 2) ℂ →L[ℝ] RealTest := SchwartzMap.postcompCLM Complex.reCLM
  exact L.continuous.comp ((continuous_schwartz_shift (g.postcompCLM Complex.ofRealCLM)).comp
    continuous_neg)

private theorem commute_direction (g : RealTest) (v w : Point 2) :
    ∂_{v} (∂_{w} g) = ∂_{w} (∂_{v} g) := by
  apply SchwartzMap.ext
  intro x
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((g.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  change fderiv ℝ (fun y => fderiv ℝ g y w) x v = fderiv ℝ (fun y => fderiv ℝ g y v) x w
  rw [fderiv_clm_apply hd (differentiableAt_const w),
    fderiv_clm_apply hd (differentiableAt_const v)]
  simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply]
  exact (g.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp) v w

private theorem commute_iterated (g : RealTest) (v : Point 2) {n : ℕ} (m : Fin n → Point 2) :
    ∂^{m} (∂_{v} g) = ∂_{v} (∂^{m} g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left,iteratedLineDerivOp_succ_left,ih,commute_direction]

private theorem iterated_direction (g : RealTest) (v x : Point 2) (n : ℕ) :
    iteratedFDeriv ℝ n (∂_{v} g : RealTest) x = fderiv ℝ (iteratedFDeriv ℝ n g) x v := by
  have hd := (g.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) x
  ext m
  rw [← fderiv_continuousMultilinear_apply_const_apply hd,
    ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,commute_iterated]
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

private theorem iterated_shift_sub (g : RealTest) (v x : Point 2) (n : ℕ) :
    iteratedFDeriv ℝ n (g.compSubConstCLM ℝ (-v) - g : RealTest) x =
      iteratedFDeriv ℝ n g (x + v) - iteratedFDeriv ℝ n g x := by
  change iteratedFDeriv ℝ n (⇑(g.compSubConstCLM ℝ (-v)) - ⇑g) x = _
  rw [iteratedFDeriv_sub_apply ((g.compSubConstCLM ℝ (-v)).smooth _).contDiffAt
    (g.smooth _).contDiffAt,← sub_neg_eq_add]
  exact congrArg (· - iteratedFDeriv ℝ n g x) (iteratedFDeriv_comp_sub (f := ⇑g) n (-v) x)

private theorem norm_iterated_shift_sub (g : RealTest) (v x : Point 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (g.compSubConstCLM ℝ (-v) - g : RealTest) x‖ =
      ‖fderiv ℝ (iteratedFDeriv ℝ n g) (x+v) - fderiv ℝ (iteratedFDeriv ℝ n g) x‖ := by
  rw [iterated_shift_sub]
  let D := fderiv ℝ (iteratedFDeriv ℝ n ⇑g)
  let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Point 2) ℝ).symm
  exact (dist_eq_norm (e (D (x+v))) (e (D x))).symm.trans
    ((e.isometry.dist_eq (D (x+v)) (D x)).trans (dist_eq_norm _ _))

private theorem iterated_remainder (g : RealTest) (v x : Point 2) (n : ℕ) :
    iteratedFDeriv ℝ n (g.compSubConstCLM ℝ (-v) - g - ∂_{v} g : RealTest) x =
      iteratedFDeriv ℝ n g (x+v) - iteratedFDeriv ℝ n g x -
        fderiv ℝ (iteratedFDeriv ℝ n g) x v := by
  let d : RealTest := g.compSubConstCLM ℝ (-v) - g
  change iteratedFDeriv ℝ n (⇑d - ⇑(∂_{v} g : RealTest)) x = _
  rw [iteratedFDeriv_sub_apply (d.smooth _).contDiffAt ((∂_{v} g : RealTest).smooth _).contDiffAt,
    iterated_direction]
  exact congrArg (· - _) (iterated_shift_sub g v x n)

private theorem seminorm_remainder_le (g : RealTest) (k n : ℕ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hs : ∀ v : Point 2, ‖v‖ < δ →
      SchwartzMap.seminorm ℝ k (n+1) (g.compSubConstCLM ℝ (-v) - g) < ε)
    {h : Point 2} (hh : ‖h‖ < δ) :
    SchwartzMap.seminorm ℝ k n (g.compSubConstCLM ℝ (-h) - g - ∂_{h} g) ≤ ε * ‖h‖ := by
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) ?_
  intro x
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx,zero_mul]
    positivity
  have hx' : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  let D := iteratedFDeriv ℝ n (⇑g)
  have hD : Differentiable ℝ D :=
    (g.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have hbound (z : Point 2) (hz : z ∈ Metric.ball x δ) :
      ‖fderiv ℝ D z - fderiv ℝ D x‖ ≤ ε / ‖x‖ ^ k := by
    have hh' := (SchwartzMap.le_seminorm ℝ k (n+1)
      (g.compSubConstCLM ℝ (-(z-x)) - g) x).trans (hs (z-x) (by
        rwa [← dist_eq_norm,← Metric.mem_ball])).le
    rw [norm_iterated_shift_sub,add_sub_cancel] at hh'
    exact (le_div_iff₀ hx').mpr ((mul_comm _ _).trans_le hh')
  have hin : x+h ∈ Metric.ball x δ := by
    rwa [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
  have he := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hD z) hbound (Metric.mem_ball_self hδ) hin
  rw [add_sub_cancel_left] at he
  rw [iterated_remainder]
  refine (mul_le_mul_of_nonneg_left he hx'.le).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hx]

theorem tendsto_shift_remainder (g : RealTest) :
    Tendsto (fun h : Point 2 => ‖h‖⁻¹ • (g.compSubConstCLM ℝ (-h) - g - ∂_{h} g))
      (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun h : Point 2 => g.compSubConstCLM ℝ (-h)) (𝓝 0) (𝓝 g) := by
    simpa using (continuous_real_shift g).tendsto 0
  rw [(schwartz_withSeminorms ℝ (Point 2) ℝ).tendsto_nhds] at hc ⊢
  rintro ⟨k,n⟩ ε hε
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp (hc (k,n+1) (ε/2) (half_pos hε))
  have hs (v : Point 2) (hv : ‖v‖ < δ) :
      SchwartzMap.seminorm ℝ k (n+1) (g.compSubConstCLM ℝ (-v) - g) < ε/2 :=
    hsmall (mem_ball_zero_iff.mpr hv)
  filter_upwards [Metric.ball_mem_nhds (0 : Point 2) hδ] with h hh
  rw [sub_zero,map_smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  by_cases hz : h = 0
  · simpa only [hz,norm_zero,inv_zero,zero_mul] using hε
  apply (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz)).mpr
  refine (seminorm_remainder_le g k n hδ (half_pos hε) hs (mem_ball_zero_iff.mp hh)).trans_lt ?_
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (half_lt_self hε) (norm_pos_iff.mpr hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
