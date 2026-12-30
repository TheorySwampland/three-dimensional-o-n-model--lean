module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Chart.Jacobian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rescale
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-! Transport compact test functions through the two faces of the angular
chart. Smoothness follows from the local inverse on the compact support.
The spectral integral uses the ordinary absolute Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology
open Projection (Inside)

variable {b : Bool} {t : ℝ} {f g : RealTest}

/-- The test g in the indicated chart has values f, extended by zero. -/
structure Image (b : Bool) (t : ℝ) (f g : RealTest) : Prop where
  inside : Inside (face b t '' tsupport ⇑f) g
  apply : ∀ x ∈ domain, g (face b t x) = f x

theorem Image.unique {u : RealTest} (h : Image b t f g) (h' : Image b t f u)
    (hf : Inside domain f) : g = u := by
  refine SchwartzMap.ext fun y => ?_
  by_cases hy : y ∈ face b t '' tsupport ⇑f
  · obtain ⟨x,hx,rfl⟩ := hy
    rw [h.apply _ (hf.2 hx),h'.apply _ (hf.2 hx)]
  rw [image_eq_zero_of_notMem_tsupport (fun hx => hy (h.inside.2 hx)),
    image_eq_zero_of_notMem_tsupport (fun hx => hy (h'.inside.2 hx))]

theorem exists_test (ht : t ≠ 0) (hi : InjOn (face b t) domain) (hf : Inside domain f) :
    ∃ g : RealTest, Image b t f g := by
  classical
  let F := face b t
  let u (y : Point 2) := if y ∈ F '' domain then f (Function.invFunOn F domain y) else 0
  have he (x) (hx : x ∈ domain) : u (F x) = f x := by
    unfold u F
    rw [ite_eq_left (mem_image_of_mem (face b t) hx),hi.leftInvOn_invFunOn hx]
  have hk : IsCompact (F '' tsupport ⇑f) := hf.1.isCompact.image (face_smooth b t).continuous
  have hu : tsupport u ⊆ F '' tsupport ⇑f := by
    refine closure_minimal (fun y hy => ?_) hk.isClosed
    by_cases h : y ∈ F '' domain
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨x,subset_tsupport _ (fun hz => hy ((he x hx).trans hz)),rfl⟩
    exact (hy (ite_eq_right h)).elim
  have hs : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport u
    · obtain ⟨x,hx,rfl⟩ := hu hy
      obtain ⟨A,hA⟩ := face_regular b ht x
      have ha : ContDiffAt ℝ ∞ F x := (face_smooth b t).contDiffAt
      let v := ha.localInverse hA (by simp)
      have hv : ContDiffAt ℝ ∞ v (F x) := ha.to_localInverse hA (by simp)
      have hvx : v (F x) = x := ha.localInverse_apply_image hA (by simp)
      have hm : ∀ᶠ y in 𝓝 (F x), v y ∈ domain :=
        hv.continuousAt.eventually (domain_open.mem_nhds (hvx.symm ▸ hf.2 hx))
      have hr : ∀ᶠ y in 𝓝 (F x), F (v y) = y :=
        (ha.hasStrictFDerivAt hA (by simp)).eventually_right_inverse
      refine (f.smooth'.contDiffAt.comp _ hv).congr_of_eventuallyEq ?_
      filter_upwards [hm,hr] with y hm' hr'
      exact (congrArg u hr').symm.trans (he _ hm')
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hy)
  have hcu : HasCompactSupport u := hk.of_isClosed_subset (isClosed_tsupport _) hu
  exact ⟨hcu.toSchwartzMap hs,⟨hcu,hu⟩,he⟩

theorem Image.integral (h : Image b t f g) (hi : InjOn (face b t) domain)
    (hf : Inside domain f) (A : Point 2 → ℂ) :
    (∫ y, (g y : ℂ) * A y) =
      ∫ x, (|t| * (Real.exp (x 1))^2 : ℝ) • ((f x : ℂ) * A (face b t x)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume domain_open.measurableSet
    (f' := fderiv ℝ (face b t))
    (fun x _ => ((face_smooth b t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    hi (fun y => (g y : ℂ) * A y)
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (s := face b t '' domain)
    (fun y hy => ?_)).symm (he.trans ?_)
  · rw [image_eq_zero_of_notMem_tsupport (fun hx => hy (image_mono hf.2 (h.inside.2 hx))),
      Complex.ofReal_zero,zero_mul]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain) (fun x hx => ?_))
  · refine setIntegral_congr_fun domain_open.measurableSet fun x hx => ?_
    rw [det_face,abs_mul,abs_of_nonneg (sq_nonneg (Real.exp (x 1))),h.apply _ hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hf.2 hx')),
      Complex.ofReal_zero,zero_mul,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
