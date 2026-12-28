module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
public import NonzeroQFT.EuclideanPullback

/-! The inverse affine map acts on the whole vector test, with one common
weight for the two spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity

open Critical QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)

variable (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (b : Point 2)

/-- Pullback along the rigid motion. -/
def rigid : SpinTest 2 →L[ℝ] SpinTest 2 :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rotationPointEquiv Q hQ)).comp
    (SchwartzMap.compSubConstCLM ℝ (-b))

theorem rigid_apply (f : SpinTest 2) (x : Point 2) :
    rigid Q hQ b f x = f (Q.mulVec x + b) := by
  change f (Q.mulVec x - -b) = _
  rw [sub_neg_eq_add]

theorem rigid_compact {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(rigid Q hQ b f) :=
  (hf.comp_homeomorph (Homeomorph.subRight (-b))).comp_homeomorph
    (rotationPointEquiv Q hQ).toHomeomorph

variable (r : Spacing)

/-- Pullback along the inverse similarity before applying the field weight. -/
def inverse : SpinTest 2 →L[ℝ] SpinTest 2 :=
  (SchwartzMap.compSubConstCLM ℝ b).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      ((rotationPointEquiv Q hQ).trans (Dilation.space r)).symm)

theorem inverse_apply (f : SpinTest 2) (x : Point 2) :
    inverse Q hQ b r f (r.val • Q.mulVec x + b) = f x := by
  let A := (rotationPointEquiv Q hQ).trans (Dilation.space r)
  change f (A.symm (A x + b - b)) = _
  rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]

theorem pull_rigid_inverse (f : SpinTest 2) :
    Dilation.pull r (rigid Q hQ b (inverse Q hQ b r f)) = f := by
  apply SchwartzMap.ext
  intro x
  change rigid Q hQ b (inverse Q hQ b r f) (r.val • x) = f x
  rw [rigid_apply]
  change inverse Q hQ b r f (rotationPointEquiv Q hQ (r.val • x) + b) = _
  rw [map_smul]
  exact inverse_apply Q hQ b r f x

/-- The transformed test at the image point has weight r^(Δ-3). -/
def test (Δ : ℝ) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  r.val ^ (Δ - 3) • inverse Q hQ b r

theorem test_apply (Δ : ℝ) (f : SpinTest 2) (x : Point 2) :
    test Q hQ b r Δ f (r.val • Q.mulVec x + b) = r.val ^ (Δ - 3) • f x := by
  change r.val ^ (Δ - 3) • inverse Q hQ b r f (r.val • Q.mulVec x + b) = _
  rw [inverse_apply]

theorem test_compact (Δ : ℝ) {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(test Q hQ b r Δ f) := by
  let A := (rotationPointEquiv Q hQ).trans (Dilation.space r)
  have hi : HasCompactSupport ⇑(inverse Q hQ b r f) :=
    (hf.comp_homeomorph A.symm.toHomeomorph).comp_homeomorph (Homeomorph.subRight b)
  exact hi.comp_left (g := fun v => r.val ^ (Δ - 3) • v) (smul_zero _)

theorem eq_test {Δ : ℝ} {f g : SpinTest 2}
    (hg : ∀ x : Point 2, g (r.val • Q.mulVec x + b) = r.val ^ (Δ - 3) • f x) :
    g = test Q hQ b r Δ f := by
  apply SchwartzMap.ext
  intro y
  obtain ⟨x, hx⟩ := ((rotationPointEquiv Q hQ).trans (Dilation.space r)).surjective (y - b)
  change r.val • Q.mulVec x = y - b at hx
  rw [← eq_sub_iff_add_eq.mp hx, hg, test_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity
end
