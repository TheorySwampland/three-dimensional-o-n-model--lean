module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Clock
public import UniqueCFT.Conformal.Spectrum.Direction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A vertical derivative at the boundary determines the generator
of the physical real translation. The closed graph is applied after
a positive imaginary translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Diamond
open UniqueCFT.Diamond.Domain (TubeAxis vertical norm_orbit mem_generatorDomain_of_hasDerivAt
  hasDerivAt_energy)
open UniqueCFT.Entropy.Pressure (heat heat_contract)
open UniqueCFT.GNS.Spectrum (closed_energy tendsto_orbit_apply)
open Axis.Dilation (Continues)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U V : OneParameterUnitaryGroup H} {A B : TubeAxis H} {x y : H} {s t : ℝ}

theorem smooth_time (h : Continues A U) (ht : 0 < t) (x : H) :
    heat A t x ∈ U.generatorDomain := by
  have hz : 0 < (vertical t).im := by simpa using ht
  have hd := ((A.upper x).hol.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).hasDerivAt
  have hs : HasDerivAt (fun s : ℝ => vertical t + (s : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add (vertical t)
  have hm := hd.scomp_of_eq (0:ℝ) hs (by simp)
  apply mem_generatorDomain_of_hasDerivAt U
    (v := deriv (fun z => A.act z x) (vertical t))
  simpa only [Function.comp_def,h.add_real hz.le,h.commute hz.le,one_smul,heat] using hm

theorem heat_rate_of (h : Continues A U) (hx : x ∈ U.generatorDomain) :
    Rate (heat A) x (-(Domain.energy U x)) := by
  have hd := (h.vertical_within hx 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _)] at hd
  unfold Rate
  simpa only [slope_fun_def,sub_zero,vsub_eq_sub,heat,
    show vertical (0:ℝ) = 0 by simp [vertical],h.zero] using hd

theorem branch (h : Continues A U) : Branch (heat A) where
  contract _ ht x := heat_contract ht.le x
  strong := h.heat_tendsto
  add _ hs _ ht x := h.heat.add _ _ hs.le ht.le x
  symmetric _ ht := h.symmetric ht.le
  smooth _ ht x := ⟨_,heat_rate_of h (smooth_time h ht x)⟩

theorem time_domain (h : Continues A U) (hx : x ∈ domain (heat A)) :
    x ∈ U.generatorDomain ∧ Domain.energy U x = generator (heat A) x := by
  have he (t : ℝ) (ht : 0 < t) :
      Domain.energy U (heat A t x) = heat A t (generator (heat A) x) := by
    have hd := (rate_generator hx).through (heat A t) fun s hs => by
      rw [← (branch h).add _ ht _ hs, add_comm, (branch h).add _ hs _ ht]
    rw [map_neg] at hd
    exact neg_injective ((heat_rate_of h (smooth_time h ht x)).unique hd)
  apply closed_energy U (f := fun t => heat A t x) _ ((branch h).strong x)
  · refine ((branch h).strong _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he _ ht).symm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact smooth_time h ht x

theorem axis_derivative (h : Continues A U) (hx : x ∈ domain (heat A)) :
    HasDerivAt (fun t => U.U t x) (Complex.I • generator (heat A) x) 0 := by
  rw [← (time_domain h hx).2]
  exact hasDerivAt_energy U (time_domain h hx).1

theorem difference_derivative (ha : Continues A U) (hb : Continues B V)
    (hx : x ∈ domain (heat A)) (hy : x ∈ domain (heat B)) :
    HasDerivAt (fun t => U.U t (V.U (-t) x))
      (Complex.I • (generator (heat A) x - generator (heat B) x)) 0 := by
  have h₁ := (axis_derivative ha hx).tendsto_slope_zero
  have h₂ : HasDerivAt (fun t => V.U (-t) x) (-(Complex.I • generator (heat B) x)) 0 := by
    simpa only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul] using
      (axis_derivative hb hy).scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  rw [hasDerivAt_iff_tendsto_slope_zero,smul_sub,sub_eq_add_neg,add_comm]
  refine ((tendsto_orbit_apply U h₂.tendsto_slope_zero).add h₁).congr fun t => ?_
  simp only [zero_add,neg_zero,U.zero,V.zero,one_apply_eq_self]
  rw [ContinuousLinearMap.map_smul_of_tower,map_sub,← smul_add,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
