module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Polar

/-! The null squares span the symmetric trace-zero matrices. Project a
matrix unit onto its symmetric part and subtract the trace on the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {P : MatrixSpace N → Prop}

theorem basis_square (a : Fin N) : square (basis a) = Matrix.single a a 1 :=
  (Matrix.single_eq_single_vecMulVec_single _ _).symm

theorem basis_cross (a b : Fin N) :
    cross (basis a) (basis b) = Matrix.single a b 1 + Matrix.single b a 1 := by
  rw [Matrix.single_eq_single_vecMulVec_single,Matrix.single_eq_single_vecMulVec_single]
  rfl

theorem tensor_units (h : Linear P) (hij : i ≠ j)
    (hP : ∀ g : Fin N → ℝ, (∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) → P (square (Circle.null i g))) :
    (∀ a, P (square (basis i) - square (basis a))) ∧
      ∀ a b, a ≠ b → P (cross (basis a) (basis b)) := by
  have h0 := h.zero (hP _ (Duration.direction_unit hij true))
  have h1 (a : Fin N) (ha : i ≠ a) :
      P (square (basis i) - square (basis a)) ∧ P (cross (basis i) (basis a)) := by
    simpa only [axis_complex] using polar h hP (axis_zero ha) (Duration.direction_unit ha true)
  constructor
  · intro a
    by_cases ha : i = a
    · rw [ha,sub_self]
      exact h0
    · exact (h1 a ha).1
  · intro a b hab
    by_cases ha : i = a
    · subst a
      exact (h1 b hab).2
    by_cases hb : i = b
    · subst b
      rw [cross,add_comm]
      exact (h1 a ha).2
    have h2 := (polar h hP (bisector_zero ha hb) (bisector_unit ha hb hab)).1
    have h3 := h.sub (h.add (h1 a ha).1 (h1 b hb).1) (h.smul 2 h2)
    rw [smul_sub,bisector_square,two_smul] at h3
    convert h3 using 1
    abel

theorem tensor_span (h : Linear P) (hij : i ≠ j)
    (hP : ∀ g : Fin N → ℝ, (∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) → P (square (Circle.null i g)))
    (T : MatrixSpace N) (hs : T.IsSymm) (ht : T.trace = 0) : P T := by
  obtain ⟨hd,hc⟩ := tensor_units h hij hP
  have h0 := h.zero (hd i)
  have h1 (A : MatrixSpace N) : P (A + A.transpose - (2 * A.trace) • square (basis i)) := by
    induction A using Matrix.induction_on' with
    | h_zero => simpa using h0
    | h_add A B hA hB =>
      rw [Matrix.transpose_add,Matrix.trace_add,mul_add,add_smul]
      convert h.add hA hB using 1
      abel
    | h_std_basis a b z =>
      rw [Matrix.transpose_single]
      by_cases hab : a = b
      · subst b
        rw [Matrix.trace_single_eq_same]
        have h2 := h.smul z (h.smul (-2) (hd a))
        rw [smul_smul,mul_neg,mul_comm z,neg_smul,smul_sub,basis_square a,
          show (2:ℂ) * z = z + z by ring,add_smul,Matrix.smul_single,smul_eq_mul,mul_one,Matrix.single_add] at h2
        rw [show (2:ℂ) * z = z + z by ring,add_smul]
        convert h2 using 1
        abel
      · rw [Matrix.trace_single_eq_of_ne _ _ _ hab,mul_zero,zero_smul,sub_zero]
        simpa only [basis_cross,smul_add,Matrix.smul_single,smul_eq_mul,mul_one] using
          h.smul z (hc a b hab)
  have h2 := h1 T
  rw [hs.eq,ht,mul_zero,zero_smul,sub_zero,← two_smul ℂ] at h2
  simpa only [inv_smul_smul₀ (two_ne_zero (α := ℂ))] using h.smul (2:ℂ)⁻¹ h2


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
