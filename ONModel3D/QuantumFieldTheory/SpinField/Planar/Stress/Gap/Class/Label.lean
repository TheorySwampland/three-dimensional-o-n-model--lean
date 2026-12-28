module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Level

/-!
# Realization of the initial polarization by its raw lattice readings

The mirror at the third axis fixes either admissible projection.
The mixed pairing of two copies of the insertion therefore converges
to the plane form at twice the mirror height.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

open QFTInfra.Lattice.MaximalCorrelation (axisReflection diagonalReflection)

variable {T : Level ν z n E} {w : T.upper}

structure Label (T : Level ν z n E) (Z : Local c n) (w : T.upper) : Prop where
  original : (T.top.left w).X = Z.X
  reflected : ∀ k σ, (T.top.right w).X k σ = Z.X k (σ ∘ axisReflection 2 0)
  axial : ∀ i, (T.top.left ⟨_, T.mirror _ (.coord i) w w.property⟩).X =
    fun k σ => Z.X k (σ ∘ axisReflection i 0)
  face : (T.top.left ⟨_, T.mirror _ .diagonal w w.property⟩).X =
    fun k σ => Z.X k (σ ∘ diagonalReflection 0 1 1 0)

theorem Label.image (h : Label T Z w) : Image T.top T.J Z w := by
  constructor
  · rw [← h.original]
    exact reads_left T.top w
  · intro i
    rw [← h.axial i]
    exact reads_left T.top _
  · rw [← h.face]
    exact reads_left T.top _

theorem Label.right (h : Label T Z w) : (T.top.right w).X = Z.X := by
  funext k σ
  rw [h.reflected]
  cases c with
  | diagonal => exact (Z.admissible k).diagonal_axis σ 2
  | shear => exact (Z.admissible k).shear_axis_two σ

theorem Label.pair (h : Label T Z w) (hu : 0 < u) :
    Tendsto (fun k => mixed ν (Z.X k) (Z.X k) 0 (twice ⌊u * n k⌋₊)) atTop
      (𝓝 (T.H (2*u) w w)) := by
  have ht := T.top.pair u hu w w
  rwa [h.original, h.right] at ht

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
