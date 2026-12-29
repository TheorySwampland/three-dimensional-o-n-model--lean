module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic matrix coefficients of the regular dynamics -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- The matrix coefficients of the regular dynamics are holomorphic in the open
upper half-plane. -/
theorem holomorphic (D : Flow E) (V : Ultrafilter ι) {n : ι → ℕ}
    (hn : Tendsto n V atTop) (x y : D.regular V) :
    DifferentiableOn ℂ (fun z => ⟪x, D.dynamics V z y⟫_ℂ) {z : ℂ | 0 < z.im} := by
  obtain ⟨a, ha⟩ := vector_surjective V hn x.val
  obtain ⟨b, hb⟩ := vector_surjective V hn y.val
  let f (i : ι) (z : ℂ) := ⟪a.val i, D.T i z (b.val i)⟫_ℂ
  let F (z : ℂ) := ⟪x, D.dynamics V z y⟫_ℂ
  let P : Set ℂ := {z : ℂ | 0 < z.im}
  have ho : IsOpen P := isOpen_lt continuous_const continuous_im
  have he (i : ι) : Differentiable ℂ (f i) :=
    (innerSL ℂ (a.val i)).differentiable.comp
      ((ContinuousLinearMap.apply ℂ (E i) (b.val i)).differentiable.comp (D.entire i))
  obtain ⟨A, hA⟩ := a.property
  obtain ⟨B, hB⟩ := b.property
  have hbound : ∀ᶠ i in V, ∀ z : ℂ, 0 ≤ z.im → ‖f i z‖ ≤ |A| * |B| := by
    refine .of_forall fun i z hz => ?_
    have hv : ‖D.T i z (b.val i)‖ ≤ ‖b.val i‖ :=
      ((D.T i z).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (D.bound i z hz))
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((hA i).trans (le_abs_self A)) (hv.trans ((hB i).trans (le_abs_self B)))
        (norm_nonneg _) (abs_nonneg _))
  have hl (z : ℂ) (hz : 0 < z.im) : Tendsto (fun i => f i z) V (𝓝 (F z)) := by
    change Tendsto (fun i : ι => f i z) (V : Filter ι) (𝓝 ⟪x.val, (D.dynamics V z y).val⟫_ℂ)
    rw [D.dynamics_apply V hz.le, ← ha, ← hb]
    exact (matrix_element V (D.time z) a b).congr fun i => by simp only [f, D.time_apply hz.le]
  have hu : TendstoLocallyUniformlyOn f F (V : Filter ι) P :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr fun K hKP hK =>
      Arc.uniform_of_bounded he (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hbound hl K hK hKP
  exact hu.differentiableOn (.of_forall fun i => (he i).differentiableOn) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
