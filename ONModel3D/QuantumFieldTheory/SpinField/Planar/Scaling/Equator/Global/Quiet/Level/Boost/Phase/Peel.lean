module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Tactic.Linarith

/-! A compact part of a test can be removed with a finite sum of smooth readings, each supported in one small rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

variable {d c Δ : ℝ} {n i : ℕ}

open Metric
open Rigid.Special.Axis.Transfer (planeComplex)
open Equator.Loop.Time.Light.Plane (rectangle mem_rectangle)

theorem coordinates : Continuous planeComplex := by
  have e (p : Plane) : planeComplex p = (p 0 : ℂ) + (p 1 : ℂ)*Complex.I :=
    (Complex.re_add_im (planeComplex p)).symm
  simp_rw [funext e]
  fun_prop

theorem coordinate_norm (p : Plane) : ‖planeComplex p‖ = ‖p‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [planeComplex,sq]

theorem small {D : Set ℂ} (ho : IsOpen D) {p : Plane} (hp : planeComplex p ∈ D) :
    ∃ W ∈ 𝓝 p, ∃ a b : ℂ, rectangle a b ⊆ D ∧ planeComplex '' W ⊆ rectangle a b := by
  obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp ho _ hp
  let z := planeComplex p
  let r := ε/3
  have hr : 0 < r := by unfold r; positivity
  refine ⟨planeComplex ⁻¹' ball z r,coordinates.continuousAt.preimage_mem_nhds
    (ball_mem_nhds _ hr),⟨z.re-r,z.im-r⟩,⟨z.re+r,z.im+r⟩,?_,?_⟩
  · intro y hy
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_rectangle.mp hy
    have ha : |(y-z).re| ≤ r := by
      rw [Complex.sub_re]
      exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₃]⟩
    have hb : |(y-z).im| ≤ r := by
      rw [Complex.sub_im]
      exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₄]⟩
    apply hε
    rw [mem_ball,dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im (y-z)).trans_lt
      ((add_le_add ha hb).trans_lt (by unfold r; linarith only [he]))
  rintro y ⟨q,hq,rfl⟩
  have hh : ‖planeComplex q - z‖ < r := (dist_eq_norm _ _).symm.trans_lt hq
  have h₁ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hh)
  have h₂ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hh)
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im] at h₂
  exact mem_rectangle.mpr ⟨⟨by linarith only [h₁.1],by linarith only [h₂.1]⟩,
    by linarith only [h₁.2],by linarith only [h₂.2]⟩

theorem peel {K : Set Plane} (hk : IsCompact K) {P : (Plane → ℝ) → Prop}
    (h₀ : P 0) (ha : ∀ f g, P f → P g → P (f+g))
    (hp : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ W → P f) :
    ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ tsupport f ∧
        Disjoint (tsupport g) K ∧ P (f-g) := by
  let test := fun s : Set Plane => ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ tsupport f ∧
      Disjoint (tsupport g) s ∧ P (f-g)
  apply IsCompact.induction_on (s := K) hk (p := test)
  · exact fun f hf _ => ⟨f,hf,Subset.rfl,by simp,by rwa [sub_self]⟩
  · intro s t hst ht f hf hc
    obtain ⟨g,hg,h₁,h₂,h₃⟩ := ht f hf hc
    exact ⟨g,hg,h₁,h₂.mono_right hst,h₃⟩
  · intro s t hs ht f hf hc
    obtain ⟨g,hg,h₁,h₂,h₃⟩ := hs f hf hc
    obtain ⟨w,hw,hw₁,hw₂,hw₃⟩ := ht g hg (hc.of_isClosed_subset (isClosed_tsupport _) h₁)
    exact ⟨w,hw,hw₁.trans h₁,disjoint_union_right.mpr ⟨h₂.mono_left hw₁,hw₂⟩,by
      simpa only [sub_add_sub_cancel] using ha _ _ h₃ hw₃⟩
  intro x hx
  obtain ⟨W,hW,hw⟩ := hp x hx
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  let u : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨{y | u =ᶠ[𝓝 y] (1 : Plane → ℝ)},
    mem_nhdsWithin_of_mem_nhds u.eventuallyEq_one.eventuallyEq_nhds,?_⟩
  intro f hf hc
  let w := fun p => u p * f p
  have hw' : ContDiff ℝ ∞ w := u.contDiff.mul hf
  refine ⟨f-w,hf.sub hw',?_,?_,?_⟩
  · refine closure_mono (show Function.support (f-w) ⊆ Function.support f from ?_)
    intro z hz hfz
    exact hz (by simp only [Pi.sub_apply,w,hfz,mul_zero,sub_self])
  · refine disjoint_left.mpr fun z hz hz' => ?_
    have he : u =ᶠ[𝓝 z] (1 : Plane → ℝ) := hz'
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hz
    filter_upwards [he] with y hy
    simp only [Pi.sub_apply,w,hy,Pi.one_apply,one_mul,sub_self,Pi.zero_apply]
  rw [sub_sub_cancel]
  exact hw w hw' hc.mul_left (tsupport_mul_subset_left.trans (u.tsupport_eq.subset.trans h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
