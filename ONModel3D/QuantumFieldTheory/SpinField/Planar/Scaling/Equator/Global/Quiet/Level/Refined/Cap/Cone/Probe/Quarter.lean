module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Placement
public import UniqueCFT.Analysis.Modular.Conjugation

/-! The unit disk conjugation relates the two real quarter vectors.
It commutes with modular time and reverses the normalization scale. -/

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

theorem opposite (X : Row.self A) (Y : Row.self A.commutant) (he : Y.val Ω = J.act (X.val Ω)) :
    (Row.opposite q.disk.1 q.disk.2) Y = (Row.quarter q.disk.1 q.disk.2) X := by
  have w : Cyclic A.commutant.commutant Ω := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact q.disk.1
  obtain ⟨Y',hY,hy⟩ := Pass.change_side q.disk.1 q.disk.2 w X
  refine Eq.trans ?_ hy
  change Quarter.test q.disk.2 w Y.val (π/2) = Quarter.test q.disk.2 w Y'.val (π/2)
  rw [Quarter.test,Quarter.test,Y.property.2,Y'.property.2,he,q.flip,hY]

theorem modular (t : ℝ) (x : H) : J.act ((unitary (standard q.disk.1 q.disk.2)) t x) = (unitary (standard q.disk.1 q.disk.2)) t (J.act x) := by
  rw [q.flip,q.flip]
  exact polar_motion _ _ _

theorem reflection (S : Stage M D P Ω J C l p)
    (X X' : Row.self A) (Y Y' : Row.self A.commutant) (hY : Y.val = J.push X.val)
    (hX' : X'.val Ω = l (log r⁻¹) ((unitary (standard q.disk.1 q.disk.2)) (-t) (X.val Ω)))
    (hY' : Y'.val Ω = l (log r) ((unitary (standard q.disk.1 q.disk.2)) (-t) (Y.val Ω))) :
    (Row.opposite q.disk.1 q.disk.2) Y' = (Row.quarter q.disk.1 q.disk.2) X' := by
  refine opposite q X' Y' ?_
  rw [hX',hY',hY,J.push_apply,S.fixed_flip,Real.log_inv,S.flip_scale,neg_neg,modular q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
