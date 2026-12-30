module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Inversion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic

/-! The closed multiplier orbit of the vacuum is fixed by inversion. The second
label of each of the other components is read from its inverted projection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


/-- The fixed subspace of the magnetic projection. -/
def MagneticSpan (D : VonNeumannAlgebra H) (Ω : H) (m : H →L[ℂ] H) : Prop :=
  ∀ x, m x = x ↔ x ∈ closure (Set.range fun A : D => A.val Ω)

theorem MagneticSpan.fixed (hm : MagneticSpan D Ω m) : m Ω = Ω :=
  (hm Ω).mpr (subset_closure ⟨1,rfl⟩)

theorem MagneticSpan.minimal (hm : MagneticSpan D Ω m) (h : Heated M D P C K m)
    {q : H →L[ℂ] H} (hq : q ∈ D) (hΩ : q Ω = Ω) : q * m = m := by
  have hi : closure (Set.range fun A : D => A.val Ω) ⊆ {x | q x = x} := by
    refine closure_minimal ?_ (isClosed_eq q.continuous continuous_id)
    rintro _ ⟨A,rfl⟩
    change q (A.val Ω) = A.val Ω
    rw [← mul_apply_eq_comp,(h.central hq A.property).eq,mul_apply_eq_comp,hΩ]
  exact ContinuousLinearMap.ext fun x => hi ((hm (m x)).mp (DFunLike.congr_fun h.idem x))

variable (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

include S g h in
theorem Heated.mirror_magnetic (hm : MagneticSpan D Ω m) : J.push m = m := by
  have hq := (h.mirror_projection S g h.mem ⟨h.idem,h.symmetric⟩ h.commute).1
  have hf := hm.minimal h hq (by rw [J.push_apply,S.fixed_flip,hm.fixed,S.fixed_flip])
  have hi := congrArg J.push hf
  rw [J.push_mul,J.push_twice,(h.central h.mem hq).eq,hf] at hi
  exact hi.symm

include g in
theorem fiber_charge {χ ψ : (F).Charge} (he : piece h I hI ψ = J.push (piece h I hI χ)) :
    (motion S h I hI).Charge χ ψ where
  scale t _ x := by
    have hv := value_bottom h I hI χ
    refine value_injective h I hI ?_
    change V (spread S h I hI t _) = V ((F).project χ (spread S h I hI t x))
    rw [value_spread,value_project,value_project,value_spread,
      h.commute_scale S g hv.mem ⟨hv.idem,hv.adjoint⟩ hv.commute]
  flip x := by
    refine value_injective h I hI ?_
    change V (mirror S h I hI _) = V ((F).project ψ (mirror S h I hI x))
    rw [value_mirror,value_project,value_project,value_mirror,he,J.push_apply,J.twice]
  time x := by
    have hv := value_bottom h I hI ψ
    refine value_injective h I hI ?_
    change V (tick S h I hI _) = V ((F).project ψ (tick S h I hI x))
    rw [value_tick,value_project,value_project,value_tick,
      h.commute_heat S g hv.mem ⟨hv.idem,hv.adjoint⟩ hv.commute zero_le_one]

include S g in
theorem charge_opposite (hm : MagneticSpan D Ω m) (χ : (F).Charge) :
    ∃ ψ : (F).Charge, piece h I hI ψ = J.push (piece h I hI χ) ∧ (F).bottom ψ = (F).bottom χ := by
  have hv := value_bottom h I hI χ
  obtain ⟨w,hw⟩ := hv.mirror_bottom S g h
  have hz := congrArg J.push (part_orthogonal h hv h.mem h.idem h.symmetric (ground_killed h I hI χ))
  rw [J.push_mul,h.mirror_magnetic S g hm,(h.central hw.mem h.mem).eq] at hz
  have h0 : m w = 0 := by
    have hi := DFunLike.congr_fun hz w
    rw [mul_apply_eq_comp,hw.own,J.push_apply,zero_apply,map_zero] at hi
    exact hi
  let ψ : Charge D P (unitRadial J l p) m := ⟨w,⟨_,_,hw⟩,h0⟩
  have ht : Bottom D P (unitRadial J l p) w ((F).bottom ψ) (piece h I hI ψ) := value_bottom h I hI ψ
  have he := ht.same h hw
  refine ⟨ψ,he,?_⟩
  rw [he] at ht
  exact ht.energy_equal hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
