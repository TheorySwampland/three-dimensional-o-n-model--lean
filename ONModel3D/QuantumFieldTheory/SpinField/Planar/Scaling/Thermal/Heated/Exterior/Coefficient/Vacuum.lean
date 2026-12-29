module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Expansion

/-! The empty magnetic word represents the denominator with the same
vacuum series as the numerator, including the coefficient of order zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Coefficient (Estimate expanded controlled)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u v : ℕ → ℕ}
    {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {M k : ℕ} {X : Config 2 (k+k)}
    {a b : ℕ → ℝ}

theorem insertion_empty (ν : State) (S : LatticeFamily) (p : RealTest)
    (R : ℕ) (hR : 0 < R) (Y : Config 2 (0+0)) :
    insertion ν S p R hR Y = 1 := by
  funext σ
  simp [insertion,gridWord,signal,XY.re]

theorem expansion_of_empty {Y : Config 2 (0+0)}
    (ha : Controlled (fun i => expanded ν S p M (u i) (hu i) X) a)
    (hb : Controlled (fun i => expanded ν S p M (u i) (hu i) Y) b) :
    Expansion ν S p (Unit.T ν) u hu M X a b := by
  refine ⟨fun i => Dose.Forest.series (M+1) (u i)
    (Dose.Cumulant.vacuum ν (Unit.T ν) (M+1) (u i) 12),.of_forall fun i =>
      Dose.Forest.constant_series _ _ (Dose.Cumulant.vacuum_empty _ _ _ _ _),ha,?_⟩
  simpa only [expanded,insertion_empty] using hb

theorem Separated.expansion_of_estimate (hs : Separated ν S p u hu v hv)
    (htu : StrictMono u) (htv : StrictMono v)
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1)
    (ha : Estimate ν S p u hu M X) (hb : Estimate ν S p v hv M X)
    {Y : Config 2 (0+0)} (ha₀ : Estimate ν S p u hu M Y) (hb₀ : Estimate ν S p v hv M Y) :
    ∃ a b, Expansion ν S p (Unit.T ν) u hu M X a b ∧
      Expansion ν S p (Unit.T ν) v hv M X a b := by
  obtain ⟨a,h₁,h₂⟩ := controlled hs htu.tendsto_atTop htv.tendsto_atTop M hi hx ha hb
  obtain ⟨b,h₃,h₄⟩ := controlled hs htu.tendsto_atTop htv.tendsto_atTop M
    (fun {i} => Fin.elim0 i) (fun i => Fin.elim0 i) ha₀ hb₀
  exact ⟨a,b,expansion_of_empty h₁ h₃,expansion_of_empty h₂ h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
