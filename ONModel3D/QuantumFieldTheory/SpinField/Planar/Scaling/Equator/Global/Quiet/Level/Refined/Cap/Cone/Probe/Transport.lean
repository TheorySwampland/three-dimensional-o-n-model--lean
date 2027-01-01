module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Stage

/-! A test in the inner disk is returned by dilation with factor
1/r. A test in the commutant of the larger disk is returned by the
reciprocal dilation. -/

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

variable (S : Stage M D P Ω J C l p) (q : Reading (M (disc 1)) Ω J l p)
local notation "D₁" => M (disc 1)
local notation "D₀" => radial J l p

variable {V : Motion H} {X : H →L[ℂ] H}

include S

theorem inside (hr : 0 < r) (hx : V.conjStarAlgEquiv X ∈ M (disc r)) :
    (l (log r⁻¹) * V).conjStarAlgEquiv X ∈ D₁ := by
  let W := l (log r⁻¹)
  have he : W.conjStarAlgEquiv (V.conjStarAlgEquiv X) ∈ conjugate W (M (disc r)) := by
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hx
  unfold W at he
  rw [S.dilate _ _ hr,Real.exp_log (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne'] at he
  exact he

theorem outside (hr : 0 < r) (hx : V.conjStarAlgEquiv X ∈ (M (disc r⁻¹)).commutant) :
    (l (log r) * V).conjStarAlgEquiv X ∈ (D₁).commutant := by
  let W := l (log r)
  have he : W.conjStarAlgEquiv (V.conjStarAlgEquiv X) ∈
      conjugate W (M (disc r⁻¹)).commutant := by
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hx
  unfold W at he
  rw [← conjugate_commutant,S.dilate _ _ (inv_pos.mpr hr),Real.exp_log hr,
    mul_inv_cancel₀ hr.ne'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
