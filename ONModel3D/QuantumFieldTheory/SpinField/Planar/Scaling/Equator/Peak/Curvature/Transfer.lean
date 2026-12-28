module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Bound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Transfer of the finite part from pointwise limits on every fixed
positive curvature. The two Taylor coefficients may vary independently
with the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology

variable {C A B v : ℝ} {x a b : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

private theorem Cutoff.transfer (w : Cutoff) (hx : Tendsto x atTop atTop)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (h : ∀ n, Expansion C (x n) (f n) (a n) (b n))
    (hf : ∀ s > 0, Tendsto (fun n => f n s) atTop (𝓝 (g s))) (hv : HasPart g v) :
    Tendsto (fun n => w.reading (x n) (f n)) atTop (𝓝 v) := by
  obtain ⟨M, hm, hw⟩ := w.bound
  let F (n : ℕ) := w.adjusted (x n) (f n) (a n) (b n)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let r (s : ℝ) := M * (3 * C * majorant s)
  have hr : Integrable r μ := (integrable_majorant.const_mul (3 * C)).const_mul M
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ := ((h n).integrable w).1
  have hd (n : ℕ) : ∀ᵐ s ∂μ, ‖F n s‖ ≤ r s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
      (h n).adjusted_le w hm hw hs
  have ht : ∀ᵐ s ∂μ, Tendsto (fun n => F n s) atTop (𝓝 (regular g A B s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using
      w.tendsto_adjusted hx ha hb hs (hf s hs)
  have hi : IntegrableOn (regular g A B) (Ioi 0) := by
    refine hr.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas ht) ?_
    filter_upwards [ht, ae_all_iff.mpr hd] with s hs hle
    exact le_of_tendsto' hs.norm hle
  rw [hv.unique (hasPart_of_integrable hi)]
  exact ((tendsto_integral_of_dominated_convergence r hmeas hr hd ht).const_mul _).congr
    (fun n => (w.reading_eq ((h n).integrable w)).symm)

/-- Recovery from the expanding interval itself. No pointwise bound
on the signal outside its two cutoffs is required. -/
theorem Cutoff.tendsto (w : Cutoff) (hx : Tendsto x atTop atTop)
    (h : ∀ᶠ n in atTop, Controlled C (x n) (f n))
    (hf : ∀ s > 0, Tendsto (fun n => f n s) atTop (𝓝 (g s))) (hv : HasPart g v) :
    Tendsto (fun n => w.reading (x n) (f n)) atTop (𝓝 v) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose a b hab using fun n => hN (n + N) (Nat.le_add_left _ _)
  let z (n : ℕ) := (a n, b n)
  have hz (n : ℕ) : z n ∈ Icc (-C) C ×ˢ Icc (-C) C :=
    ⟨abs_le.mp (hab n).constant, abs_le.mp (hab n).linear⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨⟨A, B⟩, _, k, hk, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := z ∘ u) (fun i => hz (u i))
  have hi := hu.comp hk.tendsto_atTop
  have ht := (tendsto_add_atTop_nat N).comp hi
  refine ⟨k, w.transfer (x := fun i => x (u (k i) + N)) (a := a ∘ u ∘ k) (b := b ∘ u ∘ k)
    (f := fun i => f (u (k i) + N)) (hx.comp ht) (A := A) (B := B)
    ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim)
    (fun i => hab (u (k i))) (fun s hs => (hf s hs).comp ht) hv⟩

/-- The averaged response on one actual logarithmic step has the
same finite limit when its pointwise curvature limit is independent
of the step parameter. -/
theorem Cutoff.tendsto_average (w : Cutoff) (hx : Tendsto x atTop atTop)
    {F : ℕ → ℝ → ℝ → ℝ}
    (h : ∀ᶠ n in atTop, ∀ t ∈ Ioc (0 : ℝ) 1, Controlled C (x n) (F n t))
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun t => w.reading (x n) (F n t))
      (volume.restrict (Ioc (0 : ℝ) 1)))
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0,
      Tendsto (fun n => F n t s) atTop (𝓝 (g s))) (hv : HasPart g v) :
    Tendsto (fun n => ∫ t in Ioc (0 : ℝ) 1, w.reading (x n) (F n t)) atTop (𝓝 v) := by
  obtain ⟨D, hD⟩ := w.bounded C
  have he : (∫ _t in Ioc (0 : ℝ) 1, v) = v := by simp [Real.volume_real_Ioc]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => D) hmeas ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [h] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hD _ _ (hn t ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact w.tendsto hx (h.mono fun _ hn => hn _ ht) (hf _ ht) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
