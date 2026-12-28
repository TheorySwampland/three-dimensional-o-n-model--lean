module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Compactness
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment

/-! Compactness in the moment estimates inherited from variable box
normalizations. Both estimates are closed under joint convergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

variable {X : ℕ → FieldLaw 2} {P : FieldLaw 2} {D : ℝ}

theorem Lower.limit (hl : HasFieldLimit atTop X P) (h : ∀ i, Lower (X i) D) :
    Lower P D := by
  refine ⟨(h 0).pos, fun f => ?_, fun i f R hR => ?_⟩
  · have ht := (hl.2 1 (fun _ => f)).2.2
    simp only [mixedMoment, Fin.prod_univ_one] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j => ((h j).centered f).symm)
  have ht := (hl.2 2 (fun _ => componentTest i f)).2.2
  simp only [mixedMoment, Fin.prod_const] at ht
  exact ge_of_tendsto' ((ht.const_mul D).const_mul _) (fun j => (h j).lower i f R hR)

theorem Upper.limit (hl : HasFieldLimit atTop X P) (h : ∀ i, Upper (X i) D) :
    Upper P D := by
  refine ⟨(h 0).pos, fun i n f => ?_⟩
  have ht := hl.2 (2*n) (fun _ => componentTest i f)
  simp only [mixedMoment, Fin.prod_const] at ht
  exact ⟨ht.1, le_of_tendsto' ht.2.2 fun j => ((h j).even i n f).2⟩

/-- A single subsequence for the strong-dual law and all mixed moments. -/
theorem Upper.extract (h : ∀ j, Upper (X j) D) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧ HasFieldLimit atTop (X ∘ k) P := by
  have hD := (h 0).pos
  have hw : ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧
      Tendsto (X ∘ k) atTop (𝓝 P) := by
    refine exists_weak_subseq X fun i => ⟨testSize,
      D * (2 * (4 * Real.exp 1) * envelopeConstant ^ 2), continuous_testSize,
      by positivity, fun j f => ?_⟩
    simpa only [Nat.mul_one, Nat.cast_one, mul_one, pow_one, mul_pow, mul_assoc] using
      (h j).even i 1 f
  obtain ⟨k, P, hk, ht⟩ := hw
  refine ⟨k, P, hk, hasFieldLimit_of_even_moments ht fun i n f => ?_⟩
  exact ⟨_, fun j => (h (k j)).even i n f⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
