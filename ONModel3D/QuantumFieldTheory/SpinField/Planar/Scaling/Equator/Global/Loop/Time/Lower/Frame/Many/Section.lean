module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Slices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! Positivity of the support sections and the full section data of a four-hole chart. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code)
open scoped Classical

variable {ι : Type} [Fintype ι] {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {h : ι → Set ℂ} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H}

/-- The vacuum record is carried by the magnetic support of the conditional law. -/
theorem Many.support_ac (m : Many Ω M D j h) (s : Sector Ω M D j) :
    μ.toMeasure.map m.K.read ≪ (m.K.chart m.E m.measurable).law.restrict m.E := by
  let q := m.K.chart m.E m.measurable
  refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
  rw [Measure.restrict_apply hS] at hz
  rw [Measure.map_apply m.K.measurable_read hS]
  have hm := (m.restricts S hS).marks s.vacuum
  have ho : m.e.U.conjStarAlgEquiv (Planar.Recovery.Plane.Arm.Product.cut q.law S hS) Ω = 0 := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    suffices hc : Planar.Recovery.Plane.Arm.Product.cut q.law S hS (m.e.U.symm Ω) = 0 by
      rw [hc,map_zero]
    apply Lp.ext
    filter_upwards [Planar.Recovery.Plane.Arm.Product.cut_ae q.law S hS (m.e.U.symm Ω),m.e.vacuum,
      measure_eq_zero_iff_ae_notMem.mp hz,Lp.coeFn_zero ℂ 2 q.law] with z h₁ h₂ h₃ h₄
    rw [h₁,h₄]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      by_contra hn
      exact h₃ ⟨hz,h₂.mp hn⟩
    · rw [indicator_of_notMem hz]
      rfl
  rw [ho] at hm
  exact null_of_marks hm

/-- Each nonempty group of slots meets the support with positive conditional probability. -/
theorem Many.positive (m : Many Ω M D j h) (s : Sector Ω M D j) {I : Set ι} (hI : I.Nonempty) :
    (m.K.chart m.E m.measurable).Positive I := by
  have := (Measure.isProbabilityMeasure_map_iff m.K.measurable_read.aemeasurable
    (μ := μ.toMeasure)).2 inferInstance
  exact (m.K.chart m.E m.measurable).positive_of_omission (μ.toMeasure.map m.K.read)
    (common_law m.K) m.omission (m.support_ac s) hI

/-- The rectangle rule for all splittings gives the section data of four holes. -/
theorem Many.sections {h : Fin 4 → Set ℂ} (m : Many Ω M D j h) (s : Sector Ω M D j)
    (hslice : ∀ I : Set (Fin 4), I.Nonempty → Iᶜ.Nonempty → (m.K.chart m.E m.measurable).Slices I) :
    Sections (m.K.chart m.E m.measurable) where
  positive i := m.positive s (singleton_nonempty i)
  remaining i := m.positive s (by
    obtain ⟨k,hk⟩ := exists_ne i
    exact ⟨k,hk⟩)
  slices := hslice

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
