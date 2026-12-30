module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Change

/-! Smoothing a bounded operator orbit in the real product chart.
Changing the integration variable puts every derivative on the weight
inside the same compact window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set MeasureTheory
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Set Parameter} {g : Parameter} {r : ℝ}
    {f : Parameter → ℝ}

theorem volume_haar : (volume : Measure Parameter).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure
  rw [Measure.volume_eq_prod]
  infer_instance

open Change

/-- A single compact chart window suffices for all sufficiently
small translations of all weights in a prescribed neighborhood. -/
structure Patch (K : Set Parameter) (r : ℝ) : Prop where
  regular : Regular K
  radius : 0 < r
  inside : ∀ g ∈ Metric.ball (0:Parameter) r, ∀ q ∈ Metric.ball (0:Parameter) r,
    0 < factor g q ∧ product g q ∈ K

theorem patch : ∃ K r, Patch K r := by
  obtain ⟨K,hK⟩ := regular
  obtain ⟨r,hr,hs⟩ := hK.small
  exact ⟨K,r,hK,hr,hs⟩

namespace Patch

variable (h : Patch K r)
include h

private theorem substitute (F : Integrand H) (v : H)
    (hf : ∀ q, f q ≠ 0 → q ∈ Metric.ball 0 r) (hg : g ∈ Metric.ball 0 r)
    (hd : ∀ z ∈ K, 0 < denominator g z) :
    (∫ q, f q • F.value (product g q) v) = ∫ z in K, weight f (g,z) • F.value z v := by
  have : (volume : Measure Parameter).IsAddHaarMeasure := volume_haar
  have hi : InjOn (pull g) K := by
    intro x hx y hy he
    exact (left (hd x hx)).symm.trans ((congrArg (product g) he).trans (left (hd y hy)))
  have hm : ∀ z ∈ K, HasFDerivWithinAt (pull g) (fderiv ℝ (pull g) z) K z := by
    intro z hz
    have hs : ContDiffAt ℝ ∞ (pull g) z :=
      (pull_smooth (hd z hz)).comp (f := fun x => (g,x)) z
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hs.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    h.regular.compact.measurableSet hm hi (fun q => f q • F.value (product g q) v)
  refine Eq.trans ?_ (he.trans ?_)
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    have hz : f q = 0 := by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := h.inside g hg q (hf _ hn)
      exact hq ⟨_,h₂,right h₁⟩
    rw [hz,zero_smul]
  refine setIntegral_congr_fun h.regular.compact.measurableSet fun z hz => ?_
  rw [left (hd z hz),smul_smul]
  rfl

theorem smooth (F : Integrand H) {A : Parameter → H →L[ℂ] H}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ q, f q ≠ 0 → q ∈ Metric.ball 0 r)
    (hA : ∀ g ∈ Metric.ball (0:Parameter) r, ∀ v, A g v = ∫ q, f q • F.value (product g q) v) :
    ContDiffAt ℝ ∞ A 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.regular.compact
  obtain ⟨D,ho,h₀,hd⟩ := h.regular.safe
  have hw (g) (hg : g ∈ D) (q) (hq : q ∈ K) : ContDiffAt ℝ ∞ (weight f) (g,q) :=
    weight_smooth (hd _ hg _ hq).1 (hd _ hg _ hq).2 hf
  have hm := (Window.smooth ho hw).contDiffAt (ho.mem_nhds h₀)
  have ht := (F.integrate h.regular.compact).contDiff.contDiffAt.comp
    (f := Window.sectionAt K (weight f)) 0 hm
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds h₀,Metric.ball_mem_nhds 0 h.radius] with g hg hg'
  ext v
  refine ((hA _ hg' v).trans (h.substitute F v hs hg' (fun z hz => (hd g hg z hz).1))).trans ?_
  exact (F.integrate_apply h.regular.compact (g := fun z => weight f (g,z))
    (Window.section_apply (hw g hg)) v).symm

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
