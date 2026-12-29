module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Compress
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Shift

/-! # Complex-time dynamics on the heat-generated space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Complex
open scoped ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

def dynamics (z : ℂ) : D.regular U →L[ℂ] D.regular U := D.compress U (D.time z)

/-- A nonnegative imaginary time sends each heat seed into the regular space.
The closure then also stays invariant, including at real times. -/
theorem dynamics_apply {z : ℂ} (hz : 0 ≤ z.im) (x : D.regular U) :
    (D.dynamics U z x).val = D.evolution U z x.val := by
  have hm : D.regular U ≤ (D.regular U).comap (D.evolution U z).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _
      ((D.regular_closed U).preimage (D.evolution U z).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,y,rfl⟩
    change D.evolution U z (D.evolution U (t*I) (vector U y)) ∈ D.regular U
    have hi : 0 ≤ ((t:ℂ)*I).im := by simpa using ht.le
    rw [← mul_apply_eq_comp,← D.evolution_add U hz hi]
    exact D.evolution_mem U (by simpa using add_pos_of_nonneg_of_pos hz ht) _
  change (D.regular U).starProjection (D.evolution U z x.val) = _
  exact (D.regular U).starProjection_eq_self_iff.mpr (hm x.property)

@[simp] theorem dynamics_zero : D.dynamics U 0 = 1 :=
  D.compress_one U _ (.of_forall fun i => by rw [D.time_apply (by simp),D.unit])

theorem dynamics_add {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    D.dynamics U (z+w) = D.dynamics U z * D.dynamics U w := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (D.dynamics U (z+w) x).val = (D.dynamics U z (D.dynamics U w x)).val
  have hzw : 0 ≤ (z+w).im := by simpa using add_nonneg hz hw
  rw [D.dynamics_apply U hzw,D.dynamics_apply U hz,D.dynamics_apply U hw,D.evolution_add U hz hw]
  rfl

theorem dynamics_star {z : ℂ} (hz : 0 ≤ z.im) :
    D.dynamics U (-conj z) = star (D.dynamics U z) :=
  D.compress_adjoint U _ _ (.of_forall fun i => by
    rw [D.time_apply (show 0 ≤ (-conj z).im by simpa using hz),D.time_apply hz,D.adjoint])

theorem dynamics_bound {z : ℂ} (hz : 0 ≤ z.im) : ‖D.dynamics U z‖ ≤ 1 :=
  D.norm_compress U _ zero_le_one (.of_forall fun i => by
    rw [D.time_apply hz]
    exact D.bound i z hz)

theorem dynamics_continuous (x : D.regular U) :
    ContinuousOn (fun z => D.dynamics U z x) {z : ℂ | 0 ≤ z.im} := by
  have h : ContinuousOn (fun z => D.evolution U z x.val) {z : ℂ | 0 ≤ z.im} :=
    D.regular_stable U x.property
  exact (D.regular U).orthogonalProjectionOnto.continuous.comp_continuousOn h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
