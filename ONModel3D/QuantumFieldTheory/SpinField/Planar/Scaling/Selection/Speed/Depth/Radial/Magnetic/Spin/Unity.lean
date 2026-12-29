module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Ring

/-! Sampling the coefficients of a smooth lattice partition gives
uniform approximation by compactly supported primary translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity

open Critical Filter Metric QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Topology

variable {L : ℕ} {ψ : RealTest}

private theorem partition_in_box (hL : 0 < L)
    (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hp : ∀ y : Point 2, HasSum (fun i : Site => ψ (y-(L:ℝ) • embed i)) 1)
    {N : ℕ} (hN : 60 ≤ N) {y : Point 2} (hy : ‖y‖ ≤ (L:ℝ)/3) :
    ∑ i ∈ box N, ψ ((mesh N).val⁻¹ • y-(L:ℝ) • embed i) = 1 := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [← (hp ((mesh N).val⁻¹ • y)).tsum_eq]
  symm
  apply tsum_eq_sum
  intro i hi
  by_contra hn
  have hd := weight_local hψ hn
  rw [dist_eq_norm,norm_sub_rev] at hd
  have ht := mul_le_mul_of_nonneg_left (mesh_bounds hN).1 (show 0 ≤ 5*(L:ℝ) by positivity)
  have hc : ‖center L N i‖ ≤ 3/8*(L:ℝ) :=
    (norm_le_norm_sub_add (center L N i) y).trans (by linarith only [hd,ht,hy])
  have hcut : 3/8*(L:ℝ) ≤ (mesh N).val * (L:ℝ) * (N:ℝ) :=
    (mul_le_mul_of_nonneg_right (mesh_bounds hN).2 hL'.le).trans_eq (by ring)
  apply hi
  apply mem_box_norm.mpr
  rw [center_norm] at hc
  exact le_of_mul_le_mul_left (hc.trans hcut) (mul_pos (mesh N).property hL')

theorem approx_bound (hn : ∀ y, 0 ≤ ψ y)
    (hp : ∀ y : Point 2, HasSum (fun i : Site => ψ (y-(L:ℝ) • embed i)) 1)
    {f : RealTest} {R : ℝ} (hR : ∀ y, |f y| ≤ R) (Δ : ℝ) (N : ℕ) (y : Point 2) :
    |approx Δ L N ψ f y| ≤ R := by
  let w (i : Site) := ψ ((mesh N).val⁻¹ • y-(L:ℝ) • embed i)
  have hw : ∑ i ∈ box N, w i ≤ 1 :=
    ((hp ((mesh N).val⁻¹ • y)).summable.sum_le_tsum _ fun i _ => hn _).trans_eq
      (hp ((mesh N).val⁻¹ • y)).tsum_eq
  rw [approx_apply]
  change |∑ i ∈ box N, f (center L N i)*w i| ≤ R
  calc
    _ ≤ ∑ i ∈ box N, |f (center L N i)*w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ box N, R*w i := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hn _)]
      exact mul_le_mul_of_nonneg_right (hR _) (hn _)
    _ ≤ R := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hw ((abs_nonneg (f 0)).trans (hR 0))).trans_eq (mul_one _)

theorem approx_uniform (hL : 0 < L) (hn : ∀ y, 0 ≤ ψ y)
    (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hp : ∀ y : Point 2, HasSum (fun i : Site => ψ (y-(L:ℝ) • embed i)) 1)
    {f : RealTest} (hf : tsupport ⇑f ⊆ {x | ‖x‖ ≤ (L:ℝ)/4}) (Δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ y, |approx Δ L N ψ f y-f y| ≤ ε := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hcompact : HasCompactSupport ⇑f :=
    (isCompact_closedBall (0 : Point 2) ((L:ℝ)/4)).of_isClosed_subset (isClosed_tsupport _)
      (fun x hx => mem_closedBall.mpr (by rw [dist_zero_right]; exact hf hx))
  have hUZ : UniformContinuous f := hcompact.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hUZ ε hε
  have hz {x : Point 2} (hx : (L:ℝ)/4 < ‖x‖) : f x = 0 := by
    by_contra he
    exact (not_le_of_gt hx) (hf (subset_tsupport ⇑f he))
  filter_upwards [eventually_ge_atTop (60:ℕ),
    mesh_tendsto.eventually_lt_const (div_pos hδ (by positivity : 0 < 5*(L:ℝ)))]
    with N hN hNδ y
  let w (i : Site) := ψ ((mesh N).val⁻¹ • y-(L:ℝ) • embed i)
  have hδN : 5*(L:ℝ)*(mesh N).val < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hNδ
  by_cases hy : ‖y‖ ≤ (L:ℝ)/3
  · have hw : ∑ i ∈ box N, w i = 1 := partition_in_box hL hψ hp hN hy
    have he : approx Δ L N ψ f y-f y =
        ∑ i ∈ box N, (f (center L N i)-f y)*w i := by
      rw [approx_apply]
      change (∑ i ∈ box N, f (center L N i)*w i)-f y = _
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hw,mul_one]
    rw [he]
    calc
      _ ≤ ∑ i ∈ box N, |(f (center L N i)-f y)*w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ box N, ε*w i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : w i = 0
        · simp [hi]
        have hdist : dist y (center L N i) < δ := (weight_local hψ hi).trans_lt hδN
        have hc := (hclose (dist_comm y (center L N i) ▸ hdist)).le
        rw [Real.dist_eq] at hc
        rw [abs_mul,abs_of_nonneg (hn _)]
        exact mul_le_mul_of_nonneg_right hc (hn _)
      _ = ε := by rw [← Finset.mul_sum,hw,mul_one]
  · have hfy := hz (x := y) (by linarith only [lt_of_not_ge hy,hL'])
    have hzy : approx Δ L N ψ f y = 0 := by
      rw [approx_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : w i = 0
      · change f (center L N i) * w i = 0
        rw [hi,mul_zero]
      have hd := weight_local hψ hi
      rw [dist_eq_norm] at hd
      have ht := mul_le_mul_of_nonneg_left (mesh_bounds hN).1 (show 0 ≤ 5*(L:ℝ) by positivity)
      have hcy : (L:ℝ)/4 < ‖center L N i‖ := by
        have hh := norm_le_norm_sub_add y (center L N i)
        linarith only [hh,hd,ht,lt_of_not_ge hy,hL']
      rw [hz hcy,zero_mul]
    rw [hzy,hfy,sub_zero,abs_zero]
    exact hε.le

theorem approx_supported (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)}) (Δ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f : RealTest, tsupport ⇑(approx Δ L N ψ f) ⊆ {y | ‖y‖ ≤ 2*(L:ℝ)} := by
  filter_upwards [pieces_supported ψ hψ Δ] with N hN f
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro y hy
  by_contra he
  have hz : approx Δ L N ψ f y = 0 := by
    simp only [approx,sum_apply,smul_apply,smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
    by_contra hne
    exact he (hN i hi (subset_tsupport _ hne))
  exact (Function.mem_support.mp hy) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
end
