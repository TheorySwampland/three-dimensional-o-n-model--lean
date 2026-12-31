module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic

/-! A slit needs a single ordered summand during calibration.
Use the zero magnetic projection to supply it, even when the
physical magnetic projection exhausts the space. The test,
its adjoint, and both real planes are independent of this choice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open Filter
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift LocalTest)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H}
    {C : Conjugation H} {K m : H →L[ℂ] H} (h : Thermal.Dose.Transport.Physical.Heated M D P C K m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

include h in
theorem all_parts : Thermal.Dose.Transport.Physical.Heated M D P C K 0 :=
  ⟨h.board,h.masa,h.closed,h.real,h.keeps,h.adjoint,h.compact,h.pos,
    zero_mem D,zero_mul _,map_zero _,Commute.zero_left _⟩

theorem part {Ω : H} (hΩ : ‖Ω‖ = 1) :
    Nonempty (fiber (all_parts h) I hI).Charge := by
  obtain ⟨X,Y,⟨B⟩⟩ := h.board
  have he : (1 : H →L[ℂ] H) ≠ 0 := by
    intro he
    have hz : Ω = 0 := DFunLike.congr_fun he Ω
    rw [hz,norm_zero] at hΩ
    exact zero_ne_one hΩ
  obtain ⟨x,d,e,hb,_⟩ := exists_bottom B h.masa.ge h.keeps h.adjoint h.compact h.pos
    (one_mem D) (one_mul _) ContinuousLinearMap.adjoint_one (Commute.one_left _) he
  exact ⟨⟨x,⟨d,e,hb⟩,rfl⟩⟩

local notation "F" => fiber h I hI
local notation "G" => fiber (all_parts h) I hI

private theorem test {N : VonNeumannAlgebra H} {T : (F).E →L[ℝ] (F).E}
    (ht : LocalTest F (localized h I hI N) T) :
    LocalTest G (localized (all_parts h) I hI N) T := ⟨ht.1,ht.2.1,ht.2.2⟩

variable {U : Ultrafilter ℕ} {N : ℕ → ℕ} {a : ℝ}
    {A : Frame (fiber h I hI) (U : Filter ℕ)}
    {B : Frame (fiber (all_parts h) I hI) (U : Filter ℕ)}
    {T : (fiber h I hI).E →L[ℝ] (fiber h I hI).E}

private theorem transfer (he : ∀ i (x : (F).E), A.lift i x = B.lift i x) (L : Lift B N a T) :
    Nonempty (Lift A N a T) := by
  have eqv (v) (x : (F).E) : Realizes A v x ↔ Realizes B v x := by
    simp only [Realizes,he]
  refine ⟨L.width,L.kernel,L.map,L.good,?_,?_,L.acts.cone⟩
  · exact fun v x hv => (eqv _ _).mpr (L.acts.forward v x ((eqv _ _).mp hv))
  exact fun v x hv => (eqv _ _).mpr (L.acts.back v x ((eqv _ _).mp hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
