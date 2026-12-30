module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power

/-! The dilations, the inversion and the unit heat act on the physical fiber. The unit
step of the terminal contraction is the exchange of heat and conjugate heat. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Exclusion.Detection.Mixing (RegularHeat multiplier)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

instance fiber_complete (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H)) :
    CompleteSpace (fiber h I hI).E :=
  (realPart_closed C).completeSpace_coe

section Lift
variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

/-- A real operator on the fiber. -/
def lift (A : H →L[ℂ] H) (hA : ∀ x, C.act (A x) = A (C.act x)) : (fiber h I hI).E →L[ℝ] (fiber h I hI).E :=
  restrict C A hA

theorem value_lift (A : H →L[ℂ] H) (hA : ∀ x, C.act (A x) = A (C.act x)) (x) :
    value h I hI (lift h I hI A hA x) = A (value h I hI x) := by rfl

theorem value_injective : Function.Injective (value h I hI) := fun _ _ he => Subtype.ext he

end Lift

/-- A dilation as a bounded operator. -/
@[expose] def shifted (l : Flow (Motion H)) (t : ℝ) : H →L[ℂ] H := (l t).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace H] in
theorem shifted_apply (l : Flow (Motion H)) (t : ℝ) (x : H) : shifted l t x = l t x := rfl

section Stage
variable (S : Stage M D P Ω J C l p)
include S

theorem shifted_real (t : ℝ) (x : H) : C.act (shifted l t x) = shifted l t (C.act x) := S.commute_scale t x

omit S [CompleteSpace H] in
theorem mirrored_apply (x : H) : flipped J C l 0 x = J.act (C.act x) := by
  rw [flipped_apply, mul_zero, l.zero]
  rfl

theorem mirrored_real (x : H) : C.act (flipped J C l 0 x) = flipped J C l 0 (C.act x) := by
  rw [mirrored_apply, mirrored_apply, S.commute_flip]

end Stage

variable (S : Stage M D P Ω J C l p) (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

/-- The dilation of the fiber by the factor a. -/
def spread (a : ℝ) := lift h I hI (shifted l (Real.log a)) (shifted_real S _)

/-- The inversion of the fiber. -/
def mirror := lift h I hI (flipped J C l 0) (mirrored_real S)

/-- The unit heat of the fiber. -/
def tick := lift h I hI (p 1) (h.real_keeps (S.heat 1 zero_le_one))

theorem value_spread (a : ℝ) (x) : value h I hI (spread S h I hI a x) = l (Real.log a) (value h I hI x) := by rfl

theorem value_mirror (x) : value h I hI (mirror S h I hI x) = J.act (value h I hI x) := by
  rw [mirror, value_lift, mirrored_apply, value_real]

theorem value_tick (x) : value h I hI (tick S h I hI x) = p 1 (value h I hI x) := by rfl

/-- The motions of the physical fiber. -/
@[expose] def motion : Thermal.Exclusion.Delete.Exterior.Motion (fiber h I hI) where
  L := spread S h I hI
  J := mirror S h I hI
  H := tick S h I hI
  identity v := value_injective h I hI (by
    rw [value_spread, Real.log_one, l.zero]; rfl)
  product a ha b hb v := value_injective h I hI (by
    rw [value_spread, value_spread, value_spread, Heats.dilate_add, Real.log_mul ha.ne' hb.ne'])
  dual a ha := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [value_inner, value_inner, value_spread, value_spread, Real.log_inv,
      ← flow_symm, ← (l (Real.log a)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  strong v := by
    have h₁ : ContinuousAt (fun a : ℝ => l (Real.log a) (value h I hI v)) 1 :=
      (S.heats.dilation _).continuousAt.comp (Real.continuousAt_log one_ne_zero)
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h₁
  reflect a ha v := value_injective h I hI (by
    have h₁ := S.heats.flip (Real.log a) (J.act (value h I hI v))
    rw [J.twice] at h₁
    rw [value_mirror, value_spread, value_spread, value_mirror, Real.log_inv, h₁])
  twice v := value_injective h I hI (by rw [value_mirror, value_mirror, J.twice])
  mirror := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [value_inner, value_inner, value_mirror, value_mirror, ← J.inner_eq, J.twice]
    exact inner_re_symm (𝕜 := ℂ) _ _
  symmetric := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [value_inner, value_inner, value_tick, value_tick, S.heats.symmetric 1 zero_le_one]
  injective x y he := value_injective h I hI (by
    have h₁ := congrArg (value h I hI) he
    rw [value_tick, value_tick] at h₁
    have h₂ : p 1 (value h I hI x - value h I hI y) = 0 := by rw [map_sub, h₁, sub_self]
    exact sub_eq_zero.mp (S.heats.heat_injective zero_le_one h₂))

/-- The terminal contraction is a dilated conjugate heat. -/
theorem value_terminal (t : ℝ) (x) : value h I hI ((motion S h I hI).terminal t x) =
    l (Real.log (2 * t)) (J.push (p 1) (value h I hI x)) := by
  change value h I hI (spread S h I hI _ (mirror S h I hI (tick S h I hI (mirror S h I hI x)))) = _
  rw [value_spread, value_mirror, value_tick, value_mirror, J.push_apply]

/-- The unit step of the terminal contraction. -/
theorem unit_step : (motion S h I hI).UnitStep := by
  intro e x hx
  have hr : (1/2:ℝ) ∈ Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ : unitRadial J l p (value h I hI x) = Real.exp (-e) • value h I hI x := by
    have h₂ := congrArg (value h I hI) (Module.End.mem_eigenspace_iff.mp hx)
    exact h₂
  have h₂ := S.heats.radial_power h₁ hr
  refine value_injective h I hI ?_
  change value h I hI (tick S h I hI _) = _
  rw [value_tick, value_terminal, value_terminal, S.heats.double one_pos, h₂]
  rw [show (2:ℝ) * (2 * 1) = 2 * 2 by norm_num, value_smul, multiplier, pow_one, one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  rfl

include S in
/-- The heat of the fiber is regular. -/
theorem regular : RegularHeat (fiber h I hI) where
  compact := by
    have h₁ : IsCompactOperator fun x : realPart C => unitRadial J l p x.val :=
      h.compact.comp_clm ((realPart C).subtypeL)
    exact h₁.codRestrict (V := realPart C) (fun x => (restrict C _ (h.real_keeps h.keeps) x).property)
      (realPart_closed C)
  positive x hx := by
    rw [value_inner, value_heat]
    exact h.pos _ fun he => hx (value_injective h I hI he)
  contraction x := by
    rw [← value_norm, ← value_norm, value_heat]
    exact S.heats.radial_contract ⟨unit_mem.1, unit_mem.2.le⟩ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
