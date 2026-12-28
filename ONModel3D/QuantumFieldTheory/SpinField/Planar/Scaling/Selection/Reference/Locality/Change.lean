module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Transport
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-! Conjugation of all five operators in a tuning chain. The low and
full spaces may use different changes of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def conjugate (P : X ≃L[𝕜] X) (Q : Y ≃L[𝕜] Y) (L : X →L[𝕜] Y) : X →L[𝕜] Y :=
  Q.toContinuousLinearMap.comp (L.comp P.symm.toContinuousLinearMap)

theorem intertwine (P : X ≃L[𝕜] X) (Q : Y ≃L[𝕜] Y) (L : X →L[𝕜] Y) (x : X) :
    conjugate P Q L (P x) = Q (L x) := by simp [conjugate]

theorem difference (P : X ≃L[𝕜] X) (Q : Y ≃L[𝕜] Y) (L A : X →L[𝕜] Y) :
    conjugate P Q L - conjugate P Q A = conjugate P Q (L - A) := by
  ext x
  simp [conjugate]

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (P : ∀ i, V i ≃L[𝕜] V i) (Q : ∀ i, E i ≃L[𝕜] E i) (D : Chain 𝕜 V E)

def reweight : Chain 𝕜 V E where
  Q i := conjugate (P i) (Q i) (D.Q i)
  S i := conjugate (Q i) (P i) (D.S i)
  B i := conjugate (Q i) (P i) (D.B i)
  A j := conjugate (P j.castSucc) (P j.succ) (D.A j)
  R j := conjugate (Q j.succ) (Q j.castSucc) (D.R j)
  project i x := by simp [conjugate, D.project]
  right i x := by simp [conjugate, D.right]
  transfer j x := by simp [conjugate, D.transfer]

def transport : Transport D (reweight P Q D) where
  field i := (P i).toLinearEquiv.toLinearMap
  low i := (Q i).toLinearEquiv.toLinearMap
  project i v := intertwine (P i) (Q i) (D.Q i) v
  back j x := (intertwine (Q j.succ) (Q j.castSucc) (D.R j) x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
