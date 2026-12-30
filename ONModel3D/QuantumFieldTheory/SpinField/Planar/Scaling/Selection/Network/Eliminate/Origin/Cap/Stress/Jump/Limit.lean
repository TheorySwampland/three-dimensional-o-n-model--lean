module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Box
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Exhaustion by two separated slabs. Their common omitted plane is null
for the volume integral of the divergence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

variable {R : ℝ} {J : Fin 3 → Point 2 → ℝ} {H : Point 2 → ℝ}

theorem exhaust (hH : ∀ x, H x ≠ 0 → ∀ k, |x k| < R) (hi : Integrable H) :
    Tendsto (fun s => ∫ x in slab R (-R) (-s) ∪ slab R s R, H x) (𝓝[>] 0)
      (𝓝 (∫ x, H x)) := by
  let A (s : ℝ) := slab R (-R) (-s) ∪ slab R s R
  have hm (s : ℝ) : MeasurableSet (A s) := measurableSet_Icc.union measurableSet_Icc
  change Tendsto (fun s => ∫ x in A s, H x) _ _
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun s =>
    hi.aestronglyMeasurable.indicator (hm s)) (.of_forall fun _ =>
      .of_forall fun _ => norm_indicator_le_norm_self _ _) hi.norm ?_
  have hnull : ∀ᵐ x : Point 2, x 0 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
  filter_upwards [hnull] with x hx
  refine tendsto_const_nhds.congr' ?_
  by_cases h : H x = 0
  · exact .of_forall fun s => by simp [Set.indicator,h]
  have ht := abs_lt.mp (hH x h 0)
  have hw (i : Fin 2) := (hH x h i.succ).le
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (abs_pos.mpr hx))] with s hs
  refine (indicator_of_mem ?_ H).symm
  change s < |x 0| at hs
  rcases lt_or_gt_of_ne hx with hn | hn
  · rw [abs_of_neg hn] at hs
    exact Or.inl (mem_slab.mpr ⟨⟨ht.1.le,by linarith⟩,hw⟩)
  · rw [abs_of_pos hn] at hs
    exact Or.inr (mem_slab.mpr ⟨⟨hs.le,ht.2.le⟩,hw⟩)

theorem flux_eq (hR : 0 < R)
    (hJ : ∀ i x, J i x ≠ 0 → ∀ k, |x k| < R)
    (hD : ∀ x : Point 2, x 0 ≠ 0 → ∀ i, DifferentiableAt ℝ (J i) x)
    (hi : Integrable H)
    (hdiv : ∀ x : Point 2, x 0 ≠ 0 → H x = ∑ i, fderiv ℝ (J i) x (Pi.single i 1))
    {s : ℝ} (hs : 0 < s) (hsR : s < R) :
    (∫ x in slab R (-R) (-s) ∪ slab R s R, H x) =
      (∫ z : ℂ, J 0 ![-s,z.re,z.im]) - ∫ z : ℂ, J 0 ![s,z.re,z.im] := by
  have hz (t : ℝ) (ht : |t| = R) : (∫ z : ℂ, J 0 ![t,z.re,z.im]) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_contra h
    exact (hJ _ _ h 0).ne ht
  have hd : Disjoint (slab R (-R) (-s)) (slab R s R) := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    exact (neg_lt_self hs).not_ge ((mem_slab.mp h₂).1.1.trans (mem_slab.mp h₁).1.2)
  rw [setIntegral_union hd measurableSet_Icc hi.integrableOn hi.integrableOn,
    flux_slab hJ hD hi hdiv hR (neg_le_neg hsR.le) (fun h => (neg_lt_zero.mpr hs).not_ge h.2),
    flux_slab hJ hD hi hdiv hR hsR.le (fun h => hs.not_ge h.1),
    hz (-R) ((abs_neg R).trans (abs_of_pos hR)),hz R (abs_of_pos hR),sub_zero,zero_sub,sub_eq_add_neg]

theorem flux_limit (hR : 0 < R)
    (hJ : ∀ i x, J i x ≠ 0 → ∀ k, |x k| < R) (hH : ∀ x, H x ≠ 0 → ∀ k, |x k| < R)
    (hD : ∀ x : Point 2, x 0 ≠ 0 → ∀ i, DifferentiableAt ℝ (J i) x)
    (hi : Integrable H)
    (hdiv : ∀ x : Point 2, x 0 ≠ 0 → H x = ∑ i, fderiv ℝ (J i) x (Pi.single i 1)) :
    Tendsto (fun s => (∫ z : ℂ, J 0 ![-s,z.re,z.im]) - ∫ z : ℂ, J 0 ![s,z.re,z.im])
      (𝓝[>] 0) (𝓝 (∫ x, H x)) := by
  refine (exhaust hH hi).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  exact flux_eq hR hJ hD hi hdiv hs.1 hs.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
