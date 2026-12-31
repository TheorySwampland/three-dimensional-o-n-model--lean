module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Bridge
import Mathlib.Tactic.Positivity

/-! A positive product of time and opposite heat lies in the
domains of both generators, even in the reversed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical (Heats)
open Radial (Clock energy orbit)
open Real (exp log)

variable {J : Conjugation H} {p : ℝ → H →L[ℂ] H}

/-- Identification of the reflected heat with the heat for the
opposite real-time action. -/
structure Tempered (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H))
    (J : Conjugation H) (p : ℝ → H →L[ℂ] H) : Prop where
  rel : Relations U V l
  heat : Heats J l p
  clock : Clock U p
  reverse : ∀ s, 0 ≤ s → ∀ x, J.push (p s) x = V (p s (V x))

namespace Tempered

variable (h : Tempered U V l J p)
include h

theorem reverse_order (ha : 0 < a) (hb : 0 < b) (x : H) :
    ∃ t > (0:ℝ), ∃ y, p a (J.push (p b) x) = J.push (p t) y := by
  rw [h.heat.exchange _ _ ha.le hb.le, h.heat.down _ hb.le]
  exact ⟨_,mul_pos (Real.exp_pos _) hb,_,rfl⟩

theorem reverse_orbit (ha : 0 < a) (x : H) : J.push (p a) x ∈ orbit (opposite U V) := by
  rw [h.reverse _ ha.le,Radial.mem_orbit]
  have he (t : ℝ) : opposite U V t (V (p a (V x))) = V (U t (p a (V x))) := by
    change V (U t (V (V _))) = _
    rw [h.rel.twice]
  rw [funext he]
  exact (V.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
    (Radial.mem_orbit.mp (h.clock.regular _ ha _))

omit h in
theorem reverse_energy (x : H) (hx : V x ∈ orbit U) :
    energy (opposite U V) x = V (energy U (V x)) := by
  have hd := ((Radial.mem_orbit.mp hx).differentiable (by simp) 0).hasDerivAt
  have he : HasDerivAt (fun t => opposite U V t x)
      (V (deriv (fun t => U t (V x)) 0)) 0 :=
    (V.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [energy,energy,he.deriv,map_smul]

theorem derivative (ha : 0 < a) (x : H) :
    HasDerivAt (fun t => J.push (p t) x) (-energy (opposite U V) (J.push (p a) x)) a := by
  have hm : V (J.push (p a) x) = p a (V x) := by rw [h.reverse _ ha.le,h.rel.twice]
  rw [reverse_energy (V := V) (U := U) (J.push (p a) x) (by rw [hm]; exact h.clock.regular _ ha _),hm,← map_neg]
  have he := (V.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a
    (Radial.Passage.heat_derivative h.clock ha (V x))
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ha] with t ht using h.reverse _ (le_of_lt ht) x

/-- Joint first order data of an incoming prepared label. -/
theorem prepared (ha : 0 < a) (hb : 0 < b) (x : H) :
    let y := p a (J.push (p b) x)
    y ∈ orbit U ∧ DifferentiableAt ℝ (fun t => l t y) 0 ∧
      y ∈ orbit (opposite U V) ∧ ∃ t > (0:ℝ), ∃ z, y = J.push (p t) z := by
  have he := h.reverse_order ha hb x
  refine ⟨h.clock.regular _ ha _,differentiable_dilation h.heat h.clock ha hb _,?_,he⟩
  obtain ⟨t,ht,z,hz⟩ := he
  rw [hz]
  exact h.reverse_orbit ht z

end Tempered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
