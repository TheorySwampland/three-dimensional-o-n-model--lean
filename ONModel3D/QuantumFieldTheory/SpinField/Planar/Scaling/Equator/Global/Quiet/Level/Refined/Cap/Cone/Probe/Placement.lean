module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Move
public import UniqueCFT.Conformal.Modular.Tomita

/-! The same two modular probes normalized to reciprocal radii.
Record the actual operators and their vacuum images on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Filter Set
open Real (exp log)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect expect_apply anti)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical (Stage Heats Heated radial unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A D : VonNeumannAlgebra H} {P : Set H}
    {Ω x y z : H} {J C : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {r t K B d ε : ℝ} {N : ℕ}

structure Placed (q : Reading A Ω J l p) (r t : ℝ)
    (X : Row.self A) (Y : Row.self A.commutant)
    (X' : Row.self A) (Y' : Row.self A.commutant) : Prop where
  inner : X'.val = (l (log r⁻¹) * unitary (standard q.disk.1 q.disk.2) (-t)).conjStarAlgEquiv X.val
  outer : Y'.val = (l (log r) * unitary (standard q.disk.1 q.disk.2) (-t)).conjStarAlgEquiv Y.val
  innerVector : X'.val Ω = l (log r⁻¹) (unitary (standard q.disk.1 q.disk.2) (-t) (X.val Ω))
  outerVector : Y'.val Ω = l (log r) (unitary (standard q.disk.1 q.disk.2) (-t) (Y.val Ω))
  centerX : expect Ω X'.val = 0
  centerY : expect Ω Y'.val = 0
  boundX : ‖X'‖ ≤ ‖X‖
  boundY : ‖Y'‖ ≤ ‖Y‖
  equal : Row.opposite q.disk.1 q.disk.2 Y' = Row.quarter q.disk.1 q.disk.2 X'

theorem place {V : Motion H} (hV : V Ω = Ω) (X : Row.self A)
    (hm : V.conjStarAlgEquiv X.val ∈ A) (hx : expect Ω X.val = 0) :
    ∃ Z : Row.self A, Z.val = V.conjStarAlgEquiv X.val ∧ Z.val Ω = V (X.val Ω) ∧
      expect Ω Z.val = 0 ∧ ‖Z‖ ≤ ‖X‖ := by
  let Z : Row.self A := ⟨_,hm,by rw [← map_star,X.property.2]⟩
  have he : Z.val Ω = V (X.val Ω) := by
    change V.conjStarAlgEquiv X.val Ω = _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show V.symm Ω = Ω by rw [LinearIsometryEquiv.symm_apply_eq,hV]]
  refine ⟨Z,rfl,he,?_,?_⟩
  · have hi := V.inner_map_map Ω (X.val Ω)
    rw [hV] at hi
    rw [expect_apply,he,hi]
    exact hx
  change ‖V.conjStarAlgEquiv X.val‖ ≤ ‖X.val‖
  refine (V.conjStarAlgEquiv X.val).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.norm_map]
  exact (X.val.le_opNorm _).trans_eq (by rw [V.symm.norm_map])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
