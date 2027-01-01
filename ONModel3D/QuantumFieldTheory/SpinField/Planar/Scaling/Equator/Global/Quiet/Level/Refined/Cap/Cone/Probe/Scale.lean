module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Quarter
import Mathlib.Tactic.Ring

/-! Shrinking back to the unit disk contracts the normalized row
by the radial heat. A second shrink connects two successive radii. -/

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

variable (q : Reading A Ω J l p)

local notation "D₀" => radial J l p

theorem unit (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1) (X X' : Row.self A)
    (he : X'.val Ω = l (log r⁻¹) ((unitary (standard q.disk.1 q.disk.2)) (-t) (X.val Ω))) :
    D₀ r ((Row.quarter q.disk.1 q.disk.2) X') = (unitary (standard q.disk.1 q.disk.2)) (-t) ((Row.quarter q.disk.1 q.disk.2) X) := by
  have hv := unitary_vacuum q.disk.1 q.disk.2 (-t)
  have hu := automorphism q.disk.1 q.disk.2 (-t)
  rw [Carry.move_quarter q.disk.1 q.disk.2 q.disk.1 q.disk.2 hu hv]
  refine (Filtered.shrink h q hr X' _ ?_).symm
  change ((unitary (standard q.disk.1 q.disk.2)) (-t)).conjStarAlgEquiv X.val Ω = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show ((unitary (standard q.disk.1 q.disk.2)) (-t)).symm Ω = Ω by rw [LinearIsometryEquiv.symm_apply_eq,hv],
    he,Real.log_inv,l.neg]
  exact (LinearIsometryEquiv.apply_symm_apply _ _).symm

theorem square (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1) (X X' X'' : Row.self A)
    (he : X'.val Ω = l (log r⁻¹) ((unitary (standard q.disk.1 q.disk.2)) (-t) (X.val Ω)))
    (hf : X''.val Ω = l (log (r*r)⁻¹) ((unitary (standard q.disk.1 q.disk.2)) (-t) (X.val Ω))) :
    D₀ r ((Row.quarter q.disk.1 q.disk.2) X'') = (Row.quarter q.disk.1 q.disk.2) X' := by
  refine (Filtered.shrink h q hr X'' X' ?_).symm
  rw [he,hf,Real.log_inv,Real.log_inv,Real.log_mul hr.1.ne' hr.1.ne',
    Heats.dilate_add,show log r + -(log r+log r) = -log r by ring]

theorem step (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    {X X' X'' : Row.self A} {Y Y' Y'' : Row.self A.commutant}
    (he : Placed q r t X Y X' Y') (hf : Placed q (r*r) t X Y X'' Y'') :
    D₀ r ((Row.opposite q.disk.1 q.disk.2) Y'') = (Row.opposite q.disk.1 q.disk.2) Y' ∧ D₀ r ((Row.opposite q.disk.1 q.disk.2) Y') = (unitary (standard q.disk.1 q.disk.2)) (-t) ((Row.quarter q.disk.1 q.disk.2) X) := by
  rw [he.equal,hf.equal]
  exact ⟨square q h hr _ _ _ he.innerVector hf.innerVector,unit q h hr _ _ he.innerVector⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
