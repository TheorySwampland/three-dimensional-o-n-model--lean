module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Projection.Real

/-! Project a complex reading on the conditional product law to the common record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical (Spacing)
open Scaling.Equator.Loop.Time.Light (Index)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane (data sample)

set_option maxHeartbeats 600000 in
theorem project (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (p : Index)
    (f : Law.Words p → ℂ)
    (hf : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → f x = f y) :
    ∃ z : Law.Words p → ℂ,
      (∀ x y, rest (Law.bits a (X ∪ Y) p) x = rest (Law.bits a (X ∪ Y) p) y → z x = z y) ∧
      (∑ w, Law.reference a X Y p w * ‖z w‖^2) ≤ (∑ w, Law.reference a X Y p w * ‖f w‖^2) ∧
      ∀ g : Law.Words p → ℂ,
        (∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → g x = g y) →
        (∑ w, (Law.reference a X Y p w : ℂ) * (g w * f w)) =
          ∑ w, (Law.reference a X Y p w : ℂ) * (g w * z w) := by
  let μ := data (sample p.2.1)
  have hX := Law.bits_le a X p
  have hY := Law.bits_le a Y p
  have hXY := Law.bits_disjoint a X Y p hd
  obtain ⟨r,hr,hr₂,hrg⟩ := split_project_real μ hX hY hXY
    (fun w => (f w).re) (fun x y he => congrArg Complex.re (hf x y he))
  obtain ⟨s,hs,hs₂,hsg⟩ := split_project_real μ hX hY hXY
    (fun w => (f w).im) (fun x y he => congrArg Complex.im (hf x y he))
  let z (w : Law.Words p) : ℂ := ⟨r w,s w⟩
  refine ⟨z,?_ ,?_ ,?_⟩
  · intro x y he
    rw [Law.bits_union a X Y p] at he
    exact Complex.ext (hr x y he) (hs x y he)
  · simp_rw [Complex.sq_norm,Complex.normSq_apply,← pow_two,mul_add,Finset.sum_add_distrib]
    exact add_le_add hr₂ hs₂
  · intro g hg
    have hgr x y he := congrArg Complex.re (hg x y he)
    have hgi x y he := congrArg Complex.im (hg x y he)
    apply Complex.ext
    · change Complex.reCLM _ = Complex.reCLM _
      simp only [map_sum, Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) (hrg (fun w => (g w).re) hgr) (hsg (fun w => (g w).im) hgi)
    · change Complex.imCLM _ = Complex.imCLM _
      simp only [map_sum, Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hsg (fun w => (g w).re) hgr) (hrg (fun w => (g w).im) hgi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
end
