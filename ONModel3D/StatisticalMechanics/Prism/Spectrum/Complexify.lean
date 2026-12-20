module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Tactic.Ring

/-! Complex bilinear extension of a real insertion on the spectral interval,
ising-ii/prism/layer.md, lines 43–59 and sampling.md, lines 18–30. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

variable {X : Type*} [TopologicalSpace X]

@[expose] def realPart (f : C(X, ℂ)) : C(X, ℝ) := Complex.reCLM.compLeftContinuous ℝ X f

@[expose] def imagPart (f : C(X, ℂ)) : C(X, ℝ) := Complex.imCLM.compLeftContinuous ℝ X f

@[simp] theorem realPart_apply (f : C(X, ℂ)) (x : X) : realPart f x = (f x).re := rfl

@[simp] theorem imagPart_apply (f : C(X, ℂ)) (x : X) : imagPart f x = (f x).im := rfl

private theorem realPart_smul (c : ℂ) (f : C(X, ℂ)) :
    realPart (c • f) = c.re • realPart f - c.im • imagPart f := by
  ext x
  simp [Complex.mul_re]

private theorem imagPart_smul (c : ℂ) (f : C(X, ℂ)) :
    imagPart (c • f) = c.re • imagPart f + c.im • realPart f := by
  ext x
  simp [Complex.mul_im]

variable [CompactSpace X] (D : C(X, ℝ) →L[ℝ] C(X, ℝ) →L[ℝ] ℝ)

private def realForm : C(X, ℂ) →L[ℝ] C(X, ℂ) →L[ℝ] ℝ :=
  let R := Complex.reCLM.compLeftContinuous ℝ X
  let J := Complex.imCLM.compLeftContinuous ℝ X
  D.bilinearComp R R - D.bilinearComp J J

private theorem realForm_apply (f g : C(X, ℂ)) :
    realForm D f g = D (realPart f) (realPart g) - D (imagPart f) (imagPart g) := rfl

private def extendRight : C(X, ℂ) →L[ℝ] C(X, ℂ) →L[ℂ] ℂ :=
  (StrongDual.extendRCLikeL (𝕜 := ℂ)).toContinuousLinearMap.comp (realForm D)

private theorem extendRight_apply (f g : C(X, ℂ)) :
    extendRight D f g =
      ↑(D (realPart f) (realPart g) - D (imagPart f) (imagPart g)) +
      ↑(D (realPart f) (imagPart g) + D (imagPart f) (realPart g)) * Complex.I := by
  change (StrongDual.extendRCLike (𝕜 := ℂ) (realForm D f)) g = _
  rw [StrongDual.extendRCLike_apply]
  change ↑(realForm D f g) - Complex.I * ↑(realForm D f (Complex.I • g)) = _
  simp [realForm_apply, realPart_smul, imagPart_smul]
  ring

/-- Complex linearity in both slots, with no conjugation in the first slot. -/
def complexify : C(X, ℂ) →L[ℂ] C(X, ℂ) →L[ℂ] ℂ where
  toFun := extendRight D
  map_add' := map_add (extendRight D)
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro g
    apply Complex.ext <;> simp [extendRight_apply, realPart_smul, imagPart_smul,
      Complex.mul_re, Complex.mul_im] <;> ring
  cont := (extendRight D).continuous

theorem complexify_apply (f g : C(X, ℂ)) :
    complexify D f g =
      ↑(D (realPart f) (realPart g) - D (imagPart f) (imagPart g)) +
      ↑(D (realPart f) (imagPart g) + D (imagPart f) (realPart g)) * Complex.I :=
  extendRight_apply D f g

theorem complexify_ofReal {f g : C(X, ℂ)} {u v : C(X, ℝ)}
    (hf : ∀ x, f x = (u x : ℂ)) (hg : ∀ x, g x = (v x : ℂ)) :
    complexify D f g = (D u v : ℂ) := by
  have hr : realPart f = u := by ext x; simp [hf]
  have hs : realPart g = v := by ext x; simp [hg]
  have hi : imagPart f = 0 := by ext x; simp [hf]
  have hj : imagPart g = 0 := by ext x; simp [hg]
  simp [complexify_apply, hr, hs, hi, hj]

theorem complexify_real (u v : C(X, ℝ)) :
    complexify D (Complex.ofRealCLM.compLeftContinuous ℝ X u)
      (Complex.ofRealCLM.compLeftContinuous ℝ X v) = (D u v : ℂ) :=
  complexify_ofReal D (fun _ => rfl) (fun _ => rfl)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
