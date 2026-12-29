module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Act
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Operators on the completed Hilbert ultraproduct -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]
  (U : Ultrafilter ι)

def operator (A : operators E) : Space U E →L[ℂ] Space U E :=
  ((vector U).comp (act A)).extendOfNorm (vector U)

theorem norm_act {A : operators E} {c : ℝ} (h : ∀ᶠ i in U, ‖A.val i‖ ≤ c) (x : sections E) :
    ‖vector U (act A x)‖ ≤ c * ‖vector U x‖ := by
  apply le_of_tendsto_of_tendsto (norm_vector U (act A x)) ((norm_vector U x).const_mul c)
  filter_upwards [h] with i hi
  exact ((A.val i).le_opNorm (x.val i)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

theorem operator_vector (A : operators E) (x : sections E) :
    operator U A (vector U x) = vector U (act A x) := by
  obtain ⟨c,hc⟩ := A.property
  rw [operator]
  exact LinearMap.extendOfNorm_eq (f := (vector U).comp (act A)) (e := vector U) (dense_vector U)
    ⟨c,norm_act U (A := A) (.of_forall hc)⟩ x

theorem norm_operator {A : operators E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ i in U, ‖A.val i‖ ≤ c) : ‖operator U A‖ ≤ c :=
  (operator U A).opNorm_le_bound hc (LinearMap.norm_extendOfNorm_apply_le
    (f := (vector U).comp (act A)) (e := vector U) (dense_vector U) c (norm_act U h))

theorem matrix_element (A : operators E) (x y : sections E) :
    Tendsto (fun i => ⟪x.val i,A.val i (y.val i)⟫_ℂ) U
      (𝓝 ⟪vector U x,operator U A (vector U y)⟫_ℂ) := by
  rw [operator_vector]
  exact inner_vector U x (act A y)

theorem operator_ext {S T : Space U E →L[ℂ] Space U E}
    (h : ∀ x : sections E, S (vector U x) = T (vector U x)) : S = T :=
  ContinuousLinearMap.ext fun x =>
    (dense_vector U).induction_on (p := fun y => S y = T y) x
      (isClosed_eq S.continuous T.continuous) h

theorem operator_mul {A B C : operators E}
    (h : ∀ᶠ i in U, C.val i = A.val i * B.val i) :
    operator U C = operator U A * operator U B := by
  apply operator_ext
  intro x
  change operator U C (vector U x) = operator U A (operator U B (vector U x))
  rw [operator_vector,operator_vector,operator_vector]
  apply vector_eq
  filter_upwards [h] with i hi
  simp only [act_apply,hi]
  rfl

theorem operator_one {A : operators E} (h : ∀ᶠ i in U, A.val i = 1) :
    operator U A = 1 := by
  apply operator_ext
  intro x
  rw [operator_vector]
  change vector U (act A x) = vector U x
  apply vector_eq
  filter_upwards [h] with i hi
  simp only [act_apply,hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
