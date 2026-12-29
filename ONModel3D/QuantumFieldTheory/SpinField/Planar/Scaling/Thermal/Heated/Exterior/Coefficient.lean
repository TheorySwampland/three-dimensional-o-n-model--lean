module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Vacuum

/-! Shared separated thermal and magnetic moments give the same
corrected coefficients at every support radius after a single
extraction. The critical vacuum multiplier has constant term one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Coefficient (actual)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}

theorem Separated.expansion (h : Separated ν S p u hu v hv)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) {k₀ : ℕ} {C : ℝ} (hc : 0 < C)
    (hf : Dose.Transport.Flow ν k₀ C) (htu : StrictMono u) (htv : StrictMono v)
    (M : ℕ) {k : ℕ} {X : Config 2 (k+k)} (hi : Function.Injective X)
    (hx : ∀ i, ‖X i‖ < 1) :
    ∃ a b, Expansion ν S p (Unit.T ν) u hu M X a b ∧
      Expansion ν S p (Unit.T ν) v hv M X a b := by
  let Y : Config 2 (0+0) := fun i => Fin.elim0 i
  have hi₀ : Function.Injective Y := fun {i} => Fin.elim0 i
  have hx₀ : ∀ i, ‖Y i‖ < 1 := fun i => Fin.elim0 i
  exact h.expansion_of_estimate htu htv hi hx
    (actual hν hS hp hb hc hf hu htu M hi hx)
    (actual hν hS hp hb hc hf hv htv M hi hx)
    (actual hν hS hp hb hc hf hu htu M hi₀ hx₀)
    (actual hν hS hp hb hc hf hv htv M hi₀ hx₀)

theorem Input.jets (h : Input ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    {k₀ : ℕ} {C : ℝ} (hc : 0 < C) (hf : Dose.Transport.Flow ν k₀ C)
    {k : ℕ} {X : Config 2 (k+k)} (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1) :
    Jets ν S p (Unit.T ν) Q X := by
  intro u v htu htv hu hv hl hl'
  obtain ⟨j,l,hj,hl'',hs⟩ := h u v htu htv hu hv hl hl'
  exact ⟨j,l,hj,hl'',fun M =>
    hs.expansion hν hS hp hb hc hf (htu.comp hj) (htv.comp hl'') M hi hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
