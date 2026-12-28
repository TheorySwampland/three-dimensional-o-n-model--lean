module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
import UniqueCFT.Field.GNS.Parameter
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Smooth families with common compact support differentiate in the
Schwartz topology. This permits a tempered joint distribution to act on
the derivative before any limit is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Filter
open scoped ContDiff Topology

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → SchwartzMap V E}
    {K : Set V}

private theorem seminorm_small
    (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2))
    (hk : IsCompact K) (hs : ∀ t, tsupport ⇑(u t) ⊆ K)
    (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SchwartzMap.seminorm ℝ k n (u t - u 0) < ε := by
  induction n generalizing E with
  | zero =>
    have hc : Continuous (fun p : ℝ × V => ‖p.2‖ ^ k * ‖u p.1 p.2 - u 0 p.2‖) :=
      (continuous_snd.norm.pow _).mul (hu.continuous.sub ((u 0).continuous.comp continuous_snd)).norm
    have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖x‖ ^ k * ‖u t x - u 0 x‖ < ε/2 := by
      refine hk.eventually_forall_of_forall_eventually fun x _ => ?_
      exact (hc.tendsto (0,x)).eventually (gt_mem_nhds (by simpa using half_pos hε))
    filter_upwards [hv] with t ht
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k 0 _ (half_pos hε).le ?_)
      (half_lt_self hε)
    intro x
    rw [norm_iteratedFDeriv_zero, sub_apply]
    by_cases hx : x ∈ K
    · exact (ht x hx).le
    have hz (s : ℝ) : u s x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs s h)
    rw [hz, hz, sub_zero, norm_zero, mul_zero]
    exact (half_pos hε).le
  | succ n ih =>
    let D := SchwartzMap.fderivCLM ℝ V E
    have hv := ih (u := D ∘ u) (UniqueCFT.GNS.smooth_slice_fderiv hu)
      (fun s => (tsupport_fderiv_subset ℝ).trans (hs s))
    filter_upwards [hv] with t ht
    have h : SchwartzMap.seminorm ℝ k n (D (u t - u 0)) < ε := by
      simpa only [map_sub, Function.comp_apply] using ht
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg _ _) ?_) h
    intro x
    rw [← norm_iteratedFDeriv_fderiv]
    exact SchwartzMap.le_seminorm ℝ k n (D (u t - u 0)) x

theorem continuousAt_family (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2))
    (hk : IsCompact K) (hs : ∀ t, tsupport ⇑(u t) ⊆ K) : ContinuousAt u 0 := by
  rw [ContinuousAt, (schwartz_withSeminorms ℝ V E).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  exact seminorm_small hu hk hs k n hε

theorem family_quotient (hu : ContDiff ℝ ∞ (fun p : ℝ × V => u p.1 p.2))
    (hk : IsCompact K) (hs : ∀ t, tsupport ⇑(u t) ⊆ K)
    {g : SchwartzMap V E} (hg : ∀ x, HasDerivAt (fun t => u t x) (g x) 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (u t - u 0)) (𝓝[≠] 0) (𝓝 g) := by
  let F := fun p : ℝ × V => u p.1 p.2
  let G := fun t x => fderiv ℝ F (t,x) (1,0)
  have hd (t x) : HasDerivAt (fun s => u s x) (G t x) t := by
    have hF : ContDiff ℝ ∞ F := hu
    change HasDerivAt (fun s => F (s,x)) (fderiv ℝ F (t,x) (1,0)) t
    exact (hF.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hv : ContDiff ℝ ∞ (fun p : ℝ × V => G p.1 p.2) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hsub (t : ℝ) : tsupport (G t) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro x hx
    by_contra h
    have hz : (fun s => u s x) = fun _ => 0 :=
      funext fun s => image_eq_zero_of_notMem_tsupport fun hy => h (hs s hy)
    apply hx
    exact (hd t x).unique (by rw [hz]; exact hasDerivAt_const t (0 : E))
  have hc (t : ℝ) : HasCompactSupport (G t) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (hsub t)
  let v := fun t => (hc t).toSchwartzMap (hv.comp (contDiff_const.prodMk contDiff_id))
  have he : v 0 = g := SchwartzMap.ext fun x => (hd 0 x).unique (hg x)
  rw [← he]
  exact UniqueCFT.GNS.tendsto_parameter_quotient (v := v) hu hd (continuousAt_family hv hk hsub)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
