module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Reality

/-! The physical filter provides a continuous exterior trajectory for every positive radial eigenvector. The two real components may be lifted separately at the same radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial unitRadial)
open scoped Topology InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t R d K : ℝ} {z x y : H} {X : ℝ → H}
    (h : Heats J l p) (f : Compatible J l p X)
local notation "A₀" => radial J l p
local notation "L₀" => Cone.inverse J l p
variable [CompleteSpace H] {E : StandardSubspace H}
local notation "U₀" => unitary E

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Stage Heated disc disk)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
variable {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {P : Set H} {C : Conjugation H} {m : H →L[ℂ] H}
    (hs : Space G T V) (b : Speed G T) (hd : ∀ a, M (disc a) = disk G a)
    (S : Stage M D P G.vacuum J C l p) (q : Reading (M (disc 1)) G.vacuum J l p)
    (hh : Heated M D P C (unitRadial J l p) m)
    (hΩ : ‖G.vacuum‖ = 1)


include hs b hd S hh hΩ

theorem real_admissible (he : 0 < d) (hz : J.act z = z)
    (ha : unitRadial J l p z = exp (-d) • z) :
    Admissible J l p (standard q.disk.1 q.disk.2) z := by
  obtain ⟨N,hN⟩ := exists_nat_ge (2*d+2)
  obtain ⟨B,hB,X,Y,hf⟩ := Cone.Probe.source S q hh he hz ha N
  exact ⟨fun hK hr hi ht =>
      (Cone.Probe.lift hs b hd S q hΩ hK ht hr hi hB he.le hN hf).1,
    fun hK hr hi =>
      Cone.Probe.continuous hs b hd S q hΩ hK hr hi hB he.le hN hf⟩

theorem admissible (he : 0 < d) (ha : unitRadial J l p z = exp (-d) • z) :
    Admissible J l p (standard q.disk.1 q.disk.2) z := by
  have hx := real_admissible hs b hd S q hh hΩ he (Filtered.fixed J z)
    (Filtered.real_mode S.heats ha)
  have hy := real_admissible hs b hd S q hh hΩ he (z := Filtered.imag J z)
    (Filtered.fixed J _) (Filtered.imag_mode S.heats ha)
  rw [Filtered.parts J z]
  exact hx.add S.heats hy Complex.I

include f in
theorem trajectory_continuous (he : 0 < d) (ha : unitRadial J l p z = exp (-d) • z) :
    Continuous (trajectory J l p (standard q.disk.1 q.disk.2) X z) :=
  (admissible hs b hd S q hh hΩ he ha).curve S.heats f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
