module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Push the law onto its magnetic record, approximate there by a
finite real cylinder, and pull the result back without changing the
error. A positive affine rescaling yields tests in the unit interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

open Critical MeasureTheory QFTInfra.Foundation
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {X : Field 2 → ℝ} {ε : ℝ}

theorem dense (μ : FieldLaw 2) (hm : Measurable[Magnetic.info U] X)
    (hX : MemLp X 2 μ.toMeasure) (he : 0 < ε) :
    ∃ Y, Cylinder U Y ∧ (∫ ω, (X ω - Y ω)^2 ∂μ.toMeasure) < ε := by
  obtain ⟨g,hg,rfl⟩ := hm.exists_eq_measurable_comp
  let ρ := μ.toMeasure.map (Magnetic.record U)
  have hr := Magnetic.measurable_record U
  have hi : MemLp g 2 ρ :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hr.aemeasurable).mpr hX
  obtain ⟨s,P,hp⟩ := real_dense ρ hi he
  refine ⟨_, ⟨s,P,rfl⟩, ?_⟩
  have ht : Measurable (fun ξ => (g ξ - P (s.restrict ξ))^2) :=
    (hg.sub (P.continuous.measurable.comp (Finset.measurable_restrict s))).pow_const 2
  unfold ρ at hp
  rw [integral_map hr.aemeasurable ht.aestronglyMeasurable] at hp
  exact hp

theorem Cylinder.normalize (h : Cylinder U X) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y, Cylinder U Y ∧ (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ ω, X ω = c * (2 * Y ω - 1) := by
  obtain ⟨s,P,rfl⟩ := h
  let c := ‖P‖ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  let Q (y : ↥s → ℝ) := (P y + c) / (2*c)
  have hQ (y) : Q y ∈ Set.Icc (0:ℝ) 1 := by
    have hy : |P y| ≤ c := (Real.norm_eq_abs _).symm.trans_le
      ((P.norm_coe_le_norm y).trans (le_add_of_nonneg_right zero_le_one))
    have hp := mul_pos zero_lt_two hc
    exact ⟨div_nonneg (by linarith only [(abs_le.mp hy).1]) hp.le,
      (div_le_one hp).mpr (by linarith only [(abs_le.mp hy).2])⟩
  let R := BoundedContinuousFunction.ofNormedAddCommGroup Q
    ((P.continuous.add continuous_const).div_const _) 1
    (fun y => (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (hQ y).1).trans_le (hQ y).2))
  refine ⟨c,hc,fun ω => Q (s.restrict (Magnetic.record U ω)),⟨s,R,rfl⟩,fun _ => hQ _,?_⟩
  intro ω
  unfold Q
  field_simp
  ring

theorem dense_unit (μ : FieldLaw 2) (hm : Measurable[Magnetic.info U] X)
    (hX : MemLp X 2 μ.toMeasure) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y, Cylinder U Y ∧ (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) ∧
      (∫ ω, (X ω - c * (2 * Y ω - 1))^2 ∂μ.toMeasure) < ε := by
  obtain ⟨Z,hZ,hz⟩ := dense μ hm hX he
  obtain ⟨c,hc,Y,hY,hy,heq⟩ := hZ.normalize
  refine ⟨c,hc,Y,hY,hy,?_⟩
  simp_rw [← heq]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior
