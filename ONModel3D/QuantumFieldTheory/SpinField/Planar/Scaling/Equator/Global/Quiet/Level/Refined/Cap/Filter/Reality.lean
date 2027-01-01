module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Part

/-! The closure of the real quarter image is fixed by the physical
conjugation. Both components of an arbitrary eigenvector remain
in that same energy level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open Thermal.Dose.Transport.Physical
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

open Thermal.Dose.Transport.Physical.Quarter (Reading mid_swap)

theorem quarter_fixed {B : VonNeumannAlgebra H} (q : Reading B Ω J l p)
    (hx : x ∈ (LinearMap.range (Row.quarter q.disk.1 q.disk.2)).topologicalClosure) :
    J.act x = x := by
  refine closure_minimal ?_ (isClosed_eq J.act.continuous continuous_id) hx
  rintro _ ⟨X,rfl⟩
  change J.act (Row.quarter q.disk.1 q.disk.2 X) = _
  rw [q.flip,quarter_eq,mid_swap (local_graph q.disk.1 q.disk.2 X.property.1),X.property.2]
  rfl

omit [CompleteSpace H] in
theorem real_mode (a : Heats J l p) (he : unitRadial J l p z = exp (-d) • z) :
    unitRadial J l p (real J z) = exp (-d) • real J z := by
  have hi := a.radial_mirror (r := exp (-1)) ⟨unit_mem.1,unit_mem.2.le⟩ z
  change J.act (unitRadial J l p z) = unitRadial J l p (J.act z) at hi
  rw [real,map_smul,map_add,← hi,he,← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,
    ← smul_add,smul_comm,Complex.coe_smul]

omit [CompleteSpace H] in
theorem imag_mode (a : Heats J l p) (he : unitRadial J l p z = exp (-d) • z) :
    unitRadial J l p (imag J z) = exp (-d) • imag J z := by
  apply real_mode a
  rw [map_smul,he,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
