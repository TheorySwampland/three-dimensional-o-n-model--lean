module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Localization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Combine
import Mathlib.Tactic.Positivity

/-! Both estimates use the same stationary letter table and the
same adjoint. The resulting predictor contracts strictly on the
zero-mass part of its dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

theorem assemble {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    (ht : ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ Temporal hk r C)
    (hl : ∃ (H : ℕ) (s C : ℝ), 0 < s ∧ s < 1 ∧ 0 ≤ C ∧ Localization hk H s C) :
    Nonempty (Estimates hk) := by
  obtain ⟨r,C,hr,hr',hC,ht⟩ := ht
  obtain ⟨H,s,D,hs,hs',_,hl⟩ := hl
  refine ⟨⟨H,Real.sqrt r,Real.sqrt s,max C D,Real.sqrt_pos.mpr hr,
    (Real.sqrt_lt_sqrt hr.le hr').trans_eq Real.sqrt_one,Real.sqrt_pos.mpr hs,
    (Real.sqrt_lt_sqrt hs.le hs').trans_eq Real.sqrt_one,hC.trans (le_max_left _ _),?_,?_⟩⟩
  · rw [Real.sq_sqrt hr.le]
    intro t n a f
    exact (ht t n a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg f))
  rw [Real.sq_sqrt hs.le]
  intro t n a j hj f
  exact (hl t n a j hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg f))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {S : LatticeFamily} {f : RealTest} {Δ : ℝ}

/-- The comparison uses only one conformal cluster law. The visit
threshold is chosen before the alphabet or the block side. -/
theorem prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : μ ∈ clusterLaws ν S f) (hΔ : ConformalLaw μ Δ) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {r : ℕ} {K : Channel (width r) A} {q : Letters A} {U : Reader A}
      (hc : Mixing.Interior K) (hk : K.push q = q), Mixing.Local U →
      (∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) V x)
        atTop (𝓝 (entries q V x))) →
      (∀ t j, 17 ≤ j → Tree.Visits ν q.toMeasure id (Tree.power (rule hc) t) j δ) →
      ∃ e : Estimates hk, ∀ m : ℕ,
        let P := e.prediction m
        ‖P.posterior.comp (Coupling.remove P.tests.mass P.average)‖ < 1 := by
  obtain ⟨δ,hδ,hl⟩ := localization hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ r K q U hc hk hU he hv
  obtain ⟨e⟩ := assemble (hU.temporal hν hS hμ hΔ hc (width_pos _) hk he) (hl hc hk hv)
  exact ⟨e,e.contraction⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal
