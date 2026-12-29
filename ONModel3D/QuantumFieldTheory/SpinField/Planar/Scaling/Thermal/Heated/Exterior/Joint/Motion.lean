module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Common
import Mathlib.Analysis.Calculus.MeanValue

/-! # Translation on the strong dual

The first difference of a translated Schwartz test divided by the
displacement stays in a bounded set, uniformly on bounded test sets.
This allows both the translation and the field to vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open Bornology

private theorem difference (g : SpinTest 2) (k n : ℕ) {h : Point 2} (hh : ‖h‖ < 1) :
    SchwartzMap.seminorm ℝ k n (g.compSubConstCLM ℝ h - g) ≤
      2^k * (Finset.Iic (k,n+1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g * ‖h‖ := by
  let p := (Finset.Iic (k,n+1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2 (F := SpinSpace 2)
    (E := Point 2))
  have hp := apply_nonneg p g
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg
    (mul_nonneg (by positivity) hp) (norm_nonneg _)) ?_
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(g.compSubConstCLM ℝ h) - ⇑g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((g.compSubConstCLM ℝ h).smooth _).contDiffAt
    (g.smooth _).contDiffAt,show iteratedFDeriv ℝ n ⇑(g.compSubConstCLM ℝ h) x =
      iteratedFDeriv ℝ n g (x-h) from iteratedFDeriv_comp_sub (f := ⇑g) n h x]
  let D := iteratedFDeriv ℝ n ⇑g
  have hd : Differentiable ℝ D :=
    (g.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  by_cases hx : ‖x‖^k = 0
  · rw [hx,zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) hp) (norm_nonneg _)
  have hx' : 0 < ‖x‖^k := (by positivity : 0 ≤ ‖x‖^k).lt_of_ne (Ne.symm hx)
  have hb (y) (hy : y ∈ Metric.ball x 1) :
      ‖fderiv ℝ D y‖ ≤ (2:ℝ)^k * p g / ‖x‖^k := by
    rw [le_div_iff₀ hx',mul_comm,show ‖fderiv ℝ D y‖ = ‖iteratedFDeriv ℝ (n+1) g y‖ from
      norm_fderiv_iteratedFDeriv]
    have hy' : ‖x‖ ≤ 1 + ‖y‖ := (norm_le_norm_sub_add x y).trans
      (add_le_add_left (by rw [← dist_eq_norm,dist_comm]; exact (Metric.mem_ball.mp hy).le) _)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy' _) (norm_nonneg _)).trans
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n+1)) le_rfl le_rfl g y)
  have hi : x-h ∈ Metric.ball x 1 := by
    rwa [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  have he := (convex_ball x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hd y) hb (Metric.mem_ball_self one_pos) hi
  rw [sub_right_comm x h x,sub_self,zero_sub,norm_neg] at he
  exact (mul_le_mul_of_nonneg_left he hx'.le).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ hx])

private theorem bounded_difference {B : Set (SpinTest 2)} (hB : IsVonNBounded ℝ B) :
    IsVonNBounded ℝ {f : SpinTest 2 | ∃ h : Point 2, ‖h‖ < 1 ∧ ∃ g ∈ B,
      ‖h‖⁻¹ • (g.compSubConstCLM ℝ h - g) = f} := by
  have hs := schwartz_withSeminorms ℝ (Point 2) (SpinSpace 2)
  rw [hs.isVonNBounded_iff_seminorm_bounded]
  rintro ⟨k,n⟩
  obtain ⟨C,hC,hb⟩ := (PolynormableSpace.withSeminorms ℝ (SpinTest 2)).isVonNBounded_iff_seminorm_bounded.mp
    hB ⟨_,hs.continuous_finsetSup_seminorm (Finset.Iic (k,n+1))⟩
  refine ⟨2^k*C,by positivity,?_⟩
  rintro _ ⟨h,hh,g,hg,rfl⟩
  rw [map_smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  by_cases hz : h = 0
  · simp only [hz,norm_zero,inv_zero,zero_mul]
    positivity
  rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr hz),mul_comm ‖h‖]
  exact (difference g k n hh).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (hb g hg) (by positivity)) (norm_pos_iff.mpr hz))


def transport (x : Point 2) (ω : Field 2) : Field 2 :=
  (SchwartzMap.compSubConstCLM ℝ x).precomp ℝ ω

private theorem motion_zero (ω : Field 2) :
    Tendsto (fun p : Point 2 × Field 2 => transport p.1 p.2 - p.2)
      (𝓝 (0,ω)) (𝓝 0) := by
  have hn : Tendsto (fun p : Point 2 × Field 2 => ‖p.1‖) (𝓝 (0,ω)) (𝓝 0) :=
    continuous_fst.norm.tendsto' _ _ (norm_zero)
  refine (ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).tendsto_right_iff.mpr ?_
  rintro ⟨B,ε⟩ ⟨hB,hε⟩
  let A := {f : SpinTest 2 | ∃ h : Point 2, ‖h‖ < 1 ∧ ∃ g ∈ B,
    ‖h‖⁻¹ • (g.compSubConstCLM ℝ h - g) = f}
  obtain ⟨C,hb⟩ := NormedSpace.isVonNBounded_iff' ℝ |>.mp
    ((bounded_difference hB).image ω)
  have hw : {w : Field 2 | ∀ f ∈ A, w f ∈ Metric.ball (0:ℝ) 1} ∈ 𝓝 0 :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).mem_of_mem
    (i := (A,1)) ⟨bounded_difference hB,one_pos⟩
  have ht : Tendsto (fun p : Point 2 × Field 2 => p.2 - ω) (𝓝 (0,ω)) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr continuous_snd.continuousAt
  filter_upwards [hn.eventually_lt_const one_pos,ht hw,
    (hn.mul_const (1+C)).eventually_lt_const (by rw [zero_mul]; exact hε)] with p hp hq hr
  intro g hg
  rw [Metric.mem_ball,dist_zero_right]
  let d := g.compSubConstCLM ℝ p.1 - g
  change ‖p.2 (g.compSubConstCLM ℝ p.1) - p.2 g‖ < ε
  rw [← map_sub]
  by_cases hz : p.1 = 0
  · simpa [hz] using hε
  let f := ‖p.1‖⁻¹ • d
  have hf : f ∈ A := ⟨p.1,hp,g,hg,rfl⟩
  have hb' := hq f hf
  rw [Metric.mem_ball,dist_zero_right] at hb'
  have he : p.2 d = ‖p.1‖ * ((p.2-ω) f + ω f) := by
    rw [sub_apply,sub_add_cancel]
    simp only [f,map_smul,smul_eq_mul,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  change ‖p.2 d‖ < ε
  rw [he,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hb'.le (hb _ ⟨f,hf,rfl⟩))) (norm_nonneg _)).trans_lt hr

theorem continuous_transport :
    Continuous (fun p : Point 2 × Field 2 => transport p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,ω⟩
  have ht := (motion_zero ω).add (continuous_snd.tendsto (0,ω))
  simp only [sub_add_cancel,zero_add] at ht
  have hh : Tendsto (fun p : Point 2 × Field 2 => (p.1-x,p.2)) (𝓝 (x,ω)) (𝓝 (0,ω)) :=
    ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto' _ _ (by simp)
  refine (((SchwartzMap.compSubConstCLM ℝ x).precomp ℝ).continuous.continuousAt.tendsto.comp
    (ht.comp hh)).congr fun p => ?_
  apply ContinuousLinearMap.ext
  intro g
  change p.2 ((g.compSubConstCLM ℝ x).compSubConstCLM ℝ (p.1-x)) = _
  rw [SchwartzMap.compSubConstCLM_comp,add_sub_cancel]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint
