module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical

/-!
# The character of a lattice stress insertion under a coordinate reflection

A signed permutation acts on a symmetric test by conjugation. For a
symmetric pair of matrix units the reflection character counts both
indices, including a repeated diagonal index.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Tower

theorem Motion.physical (g : Motion) (Δ b : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ+) (A : Tensor) (hA : A.IsSymm) (ξ : SpinConfiguration 2) :
    Shell.Visitor.physical Δ b z a k A (ξ ∘ g.index) =
      Shell.Visitor.physical Δ b z a k
        (cubeMatrix g.1 g.2 * A * (cubeMatrix g.1 g.2).transpose) ξ := by
  apply mul_left_cancel₀ (Shell.Visitor.ratio_pos Δ z a k).ne'
  have he (U : Tensor) (η : SpinConfiguration 2) := congrFun
    (Shell.Visitor.physical_eq Δ b z a k U).symm η
  simp only [Pi.smul_apply,smul_eq_mul] at he
  rw [he,he,Motion.index,template_rotate _ _ _ _ _ hA]

namespace Charge.Magnetic.Mirror

def axisSign (i : Fin 3) : ℝ := if i = 0 then -1 else 1

theorem direction_coord (i : Fin 3) :
    (direction ((Motion.coord 0).2 i) : ℝ) = axisSign i := by
  by_cases h : i = 0 <;> simp [Motion.coord,direction,h,axisSign]

theorem single_character (a b i j : Fin 3) :
    axisSign i * axisSign j * (Matrix.single a b 1 : Tensor) i j =
      axisSign a * axisSign b * (Matrix.single a b 1 : Tensor) i j := by
  rw [Matrix.single_apply]
  split
  · next h => rw [h.1,h.2]
  · simp

theorem pair_character (s : Fin 3 × Fin 3) (i j : Fin 3) :
    axisSign i * axisSign j * Insertion.pair s i j =
      tensorSign s * Insertion.pair s i j := by
  change _ = axisSign s.1 * axisSign s.2 * _
  rw [Insertion.pair,Matrix.add_apply,mul_add,single_character,single_character]
  rw [mul_comm (axisSign s.2) (axisSign s.1),← mul_add]

theorem coord_conjugate (s : Fin 3 × Fin 3) :
    cubeMatrix (Motion.coord 0).1 (Motion.coord 0).2 * Insertion.pair s *
        (cubeMatrix (Motion.coord 0).1 (Motion.coord 0).2).transpose =
      tensorSign s • Insertion.pair s := by
  ext i j
  rw [cubeMatrix_conjugate,direction_coord,direction_coord,Matrix.smul_apply]
  exact pair_character s i j

variable {ι : Type} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι} {n : ℕ → ℕ}
    {z : Spacing → Spacing} {Δ b C : ℝ} {R : ℕ → ℕ+} {Y : ι → PointSource n}

theorem character (hn : Tendsto n atTop atTop)
    (hs : Shell.Visitor.Schedule Δ b z (mesh ∘ n) R C)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    {a : ι} (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ)
    (j : ℕ) (ξ : SpinConfiguration 2) :
    (Y a).X j (ξ ∘ QFTInfra.LatticeMaximalCorrelation.axisReflection 0 0) =
      parity σ τ a * (Y a).X j ξ := by
  classical
  by_cases h : a ∈ Set.range σ
  · have h₀ : QFTInfra.LatticeMaximalCorrelation.axisReflection 0 0 0 = 0 := by
      funext i
      by_cases hi : i = 0 <;> simp [QFTInfra.LatticeMaximalCorrelation.axisReflection,hi]
    rw [parity,ite_eq_left h, one_mul,← h.choose_spec,hσ]
    simp only [PointSource.spin, Function.comp_apply, h₀]
  have ht : a ∈ Set.range τ := ha.resolve_left h
  have hx : (Y a).X = (PointSource.stress hn hs (Insertion.pair ht.choose)).X :=
    (congrArg (fun u => (Y u).X) ht.choose_spec.symm).trans (hτ _)
  rw [parity,ite_eq_right h,dite_eq_left ht,hx]
  change Shell.Visitor.physical Δ b z (mesh (n j)) (R j) (Insertion.pair ht.choose)
    (ξ ∘ QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0) = tensorSign ht.choose *
      Shell.Visitor.physical Δ b z (mesh (n j)) (R j) (Insertion.pair ht.choose) ξ
  rw [← Motion.coord_index,Motion.physical _ _ _ _ _ _ _ (Insertion.pair_symm _),
    coord_conjugate,Visitor.physical_smul,Pi.smul_apply,smul_eq_mul]

end Charge.Magnetic.Mirror
end Tower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
