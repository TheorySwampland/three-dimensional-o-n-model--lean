module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Placement

/-! The outside and inside placements use inverse dilations. Both estimates compare with the uncut response to the same vector on the unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Filter Set
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Cap.Local (response)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω x y z ξ q₀ : H} {U V : Motion H}
    {F : H → ℝ} {c d e f : ℝ} {K : Submodule ℂ H}
    {u : Cyclic A Ω} {v : Cyclic A.commutant Ω}
    {i : Cyclic B Ω} {i' : Cyclic B.commutant Ω}

open Real (exp log)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)
open Thermal.Dose.Transport.Physical (Stage Heats radial unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
variable {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t : ℝ} {α : ℂ} {X X' : Row.self A} {Y Y' : Row.self A.commutant}
    {q : Reading A Ω J l p}
local notation "V₋" => U * l (log r)
local notation "V₊" => U * l (log r⁻¹)


omit [CompleteSpace H] in
theorem slide (hl : 0 < r) (x : H) :
    l (log r) (l (log r⁻¹) x) = x ∧ l (log r⁻¹) (l (log r) x) = x := by
  have hi : l (log r) * l (log r⁻¹) = 1 := by
    rw [← l.add,← Real.log_mul hl.ne' (inv_pos.mpr hl).ne',mul_inv_cancel₀ hl.ne',
      Real.log_one,l.zero]
  have hj : l (log r⁻¹) * l (log r) = 1 := by
    rw [← l.add,add_comm,l.add,hi]
  exact ⟨congrArg (fun V : Motion H => V x) hi,congrArg (fun V : Motion H => V x) hj⟩

theorem rear [K.HasOrthogonalProjection] (hr : 0 < r)
    (h : Cone.Probe.Placed q r t X Y X' Y')
    (hv : V₋ Ω = Ω) (he : conjugate (V₋) A = B.commutant)
    (ha : ∀ Y : Row.self B.commutant, (response F Ω (Y.val Ω) : ℂ) = ⟪z,Row.opposite i i' Y⟫_ℂ)
    (hx : K.starProjection ((V₋).symm (z+y)) = x)
    (hξ : ξ ∈ K) (hα : ⟪x,ξ⟫_ℂ = α)
    (hz : ‖z‖ ≤ c) (hy : ‖y‖ ≤ d) (hh : ‖ξ‖ ≤ e)
    (hq : ‖Row.quarter q.disk.1 q.disk.2 X' - ξ‖ ≤ f) :
    ‖(response F Ω (U (unitary (standard q.disk.1 q.disk.2) (-t) (X.val Ω))) : ℂ) - α‖ ≤
      c*f+d*e := by
  have hi : V₋ (X'.val Ω) = U (unitary (standard q.disk.1 q.disk.2) (-t) (X.val Ω)) := by
    rw [h.innerVector]
    exact congrArg U (slide (l := l) hr _).1
  rw [← hi,respond q.disk.1 q.disk.2 hv he ha,← hα]
  exact compare hξ hx hz hy hh hq

theorem front [K.HasOrthogonalProjection] (hr : 0 < r)
    (h : Cone.Probe.Placed q r t X Y X' Y')
    (hv : V₊ Ω = Ω) (he : conjugate (V₊) A = B)
    (ha : ∀ Y : Row.self B.commutant, (response F Ω (Y.val Ω) : ℂ) = ⟪z,Row.opposite i i' Y⟫_ℂ)
    (hx : K.starProjection ((V₊).symm (z+y)) = x)
    (hξ : ξ ∈ K) (hα : ⟪x,ξ⟫_ℂ = α)
    (hz : ‖z‖ ≤ c) (hy : ‖y‖ ≤ d) (hh : ‖ξ‖ ≤ e)
    (hq : ‖Row.opposite q.disk.1 q.disk.2 Y' - ξ‖ ≤ f) :
    ‖(response F Ω (U (unitary (standard q.disk.1 q.disk.2) (-t) (Y.val Ω))) : ℂ) - α‖ ≤
      c*f+d*e := by
  have hi : V₊ (Y'.val Ω) = U (unitary (standard q.disk.1 q.disk.2) (-t) (Y.val Ω)) := by
    rw [h.outerVector]
    exact congrArg U (slide (l := l) hr _).2
  rw [← hi,respond_opposite q.disk.1 q.disk.2 hv he ha,← hα]
  exact compare hξ hx hz hy hh hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
