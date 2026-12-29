module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Upper half-plane contractions before the physical compression

The bounded dispersion of each layer can vary with the mesh. No
continuity assumption is imposed on its real-time ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

structure Flow (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] where
  T : ∀ i, ℂ → E i →L[ℂ] E i
  entire : ∀ i, Differentiable ℂ (T i)
  unit : ∀ i, T i 0 = 1
  sum : ∀ i z w, T i (z+w) = T i z * T i w
  bound : ∀ i z, 0 ≤ z.im → ‖T i z‖ ≤ 1
  adjoint : ∀ i z, star (T i z) = T i (-conj z)

namespace Flow

variable (D : Flow E) (U : Ultrafilter ι) {z w : ℂ}

def time (z : ℂ) : operators E :=
  ⟨fun i => if 0 ≤ z.im then D.T i z else 0,1,fun i => by
    split
    · exact D.bound i z ‹_›
    simp⟩

@[simp] theorem time_apply (hz : 0 ≤ z.im) (i : ι) : (D.time z).val i = D.T i z := by
  simp [time,hz]

def evolution (z : ℂ) := operator U (D.time z)

theorem evolution_bound (hz : 0 ≤ z.im) : ‖D.evolution U z‖ ≤ 1 :=
  norm_operator _ zero_le_one (.of_forall fun i => by
    rw [D.time_apply hz]
    exact D.bound i _ hz)

@[simp] theorem evolution_zero : D.evolution U 0 = 1 :=
  operator_one _ (.of_forall fun i => by rw [D.time_apply (by simp),D.unit])

theorem evolution_add (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    D.evolution U (z+w) = D.evolution U z * D.evolution U w :=
  operator_mul _ (.of_forall fun i => by
    rw [D.time_apply (show 0 ≤ (z+w).im by simpa using add_nonneg hz hw),
      D.time_apply hz,D.time_apply hw,D.sum])

theorem evolution_star (hz : 0 ≤ z.im) :
    D.evolution U (-conj z) = star (D.evolution U z) :=
  operator_adjoint _ (.of_forall fun i => by
    rw [D.time_apply (show 0 ≤ (-conj z).im by simpa using hz),D.time_apply hz,D.adjoint])

theorem evolution_vector (z : ℂ) (x : sections E) :
    D.evolution U z (vector U x) = vector U (act (D.time z) x) :=
  operator_vector U _ _

end Flow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
