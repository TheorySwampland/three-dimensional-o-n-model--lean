module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Sign
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Match

/-! # A two-sided purification estimate with a common local operator

Pad both matrices using the positive and negative parts of the
difference of the exterior Gram matrices. Matching the enlarged
columns and compressing once gives the same local contraction for
the forward and the adjoint comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I F : Type*} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]

theorem purify (A B : Matrix I F ℂ) :
    ∃ X : Matrix I I ℂ, ∃ Z : Matrix F F ℂ, ‖X‖ ≤ 1 ∧ ‖Z‖ ≤ 1 ∧
      ‖Wave.embed (X*A-B)‖ ^ 2 + ‖Wave.embed (Xᴴ*B-A)‖ ^ 2 ≤
        ((Aᴴ*A-Bᴴ*B)*Z).trace.re := by
  obtain ⟨S,T,Z,hst,hz,he⟩ := padding (Aᴴ*A) (Bᴴ*B)
    (isHermitian_conjTranspose_mul_self A) (isHermitian_conjTranspose_mul_self B)
  have hg : (fromRows A S)ᴴ * fromRows A S = (fromRows B T)ᴴ * fromRows B T := by
    rwa [conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,fromCols_mul_fromRows]
  obtain ⟨Y,hy,hf,hb⟩ := match_gram hg
  obtain ⟨X,hx,hd⟩ := matched_error hy hf hb
  exact ⟨X,Z,hx,hz,hd.trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
