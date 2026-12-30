module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction

/-! The terminal test on a physical unit disk. The quarter modular power
of a real graph vector is real, by injectivity of the conjugate heat. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open UniqueCFT.Modular (standard polar local_graph)
open UniqueCFT.Modular.Inclusion (StandardAt Ground)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Entropy.Pressure (heat)
open Equator.Rigid.Special.Axis.Dilation (Speed Space)

namespace Quarter

/-- The unit disk and its modular continuation at the middle of the strip. -/
structure Reading (A : VonNeumannAlgebra H) (Ω : H) (J : Conjugation H)
    (l : UniqueCFT.Geometry.Wedge.Flow (Motion H)) (p : ℝ → H →L[ℂ] H) : Prop where
  disk : StandardAt A Ω
  flip : ∀ x, J.act x = polar (standard disk.1 disk.2) x
  time : ∀ X ∈ A, p 1 (X Ω) = l (Real.log 2) (J.push (p 1) (atMid (standard disk.1 disk.2) (X Ω)))

theorem disk_reading {G : Ground H} {T : Translation H} {R : ℝ → Motion H}
    (h : Speed G T) (s : Space G T R) : Reading (disk G 1) G.vacuum (inversion h) (scaling h) (heat s.clock) :=
  ⟨disk_standard h one_pos,fun _ => rfl,fun _ hx => quarter_heat h s
    (local_graph (disk_standard h one_pos).1 (disk_standard h one_pos).2 hx)⟩

theorem Reading.real (S : Stage M D P Ω J C l p) (h : Heated M D P C K m)
    {A : VonNeumannAlgebra H} (r : Reading A Ω J l p) {X : H →L[ℂ] H}
    (hx : X ∈ A) (hp : ∀ x ∈ P, X x ∈ P) :
    C.act (atMid (standard r.disk.1 r.disk.2) (X Ω)) = atMid (standard r.disk.1 r.disk.2) (X Ω) := by
  let v := atMid (standard r.disk.1 r.disk.2) (X Ω)
  have he := r.time X hx
  have hf := congrArg C.act he
  rw [h.real_keeps (S.heat _ zero_le_one),S.real _ (hp _ S.vacuum),he,S.commute_scale] at hf
  have hi := (l _).injective hf
  rw [J.push_apply,S.commute_flip,h.real_keeps (S.heat _ zero_le_one),S.commute_flip] at hi
  have hh : p 1 (J.act v - J.act (C.act v)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (J.act.injective hi)
  exact (J.act.injective (sub_eq_zero.mp (S.heats.heat_injective zero_le_one hh))).symm

end Quarter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
