module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Grading

/-! The charge component of an operator. The sign convention
matches the reversed slit. Applying the adjoint of the selected
component to the vacuum gives the requested charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Grading

open Filter Function
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace Topology

variable {Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (g : Grading Γ E) (a : Γ) (T : E →L[ℝ] E) {Ω : E}

def Degree : Prop := ∀ i x, g.part i (T x) = T (g.part (i+a) x)

omit [CompleteSpace E] in
theorem shifted : Projections (fun i => g.part (i+a)) :=
  g.split.pull (f := fun i => i+a) (fun _ _ h => add_right_cancel h)

def select : E →L[ℝ] E := g.split.blocks (g.shifted a) T

theorem output (i : Γ) (x : E) :
    g.part i (g.select a T x) = g.part i (T (g.part (i+a) x)) :=
  g.split.output (g.shifted a) T i x

theorem input (i : Γ) (x : E) :
    g.select a T (g.part (i+a) x) = g.part i (T (g.part (i+a) x)) :=
  g.split.input (g.shifted a) T i x

theorem homogeneous : g.Degree a (g.select a T) :=
  fun i x => (g.output a T i x).trans (g.input a T i x).symm

theorem norm_select : ‖g.select a T‖ ≤ ‖T‖ :=
  g.split.norm_blocks (g.shifted a) T

theorem positive {K : Set E} (hc : IsClosed K) (hz : 0 ∈ K)
    (ha : ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K)
    (hp : ∀ i, ∀ x ∈ K, g.part i x ∈ K)
    (ht : ∀ x ∈ K, T x ∈ K) (x : E) (hx : x ∈ K) : g.select a T x ∈ K :=
  g.split.preserves (g.shifted a) T hc hz ha hp (fun _ => hp _) ht x hx

theorem adjoint_eq : adjoint (g.select a T) = g.select (-a) (adjoint T) := by
  apply ContinuousLinearMap.ext
  intro x
  refine g.eq fun i => ?_
  rw [g.output,select,Projections.transpose]
  have hs := (g.shifted a).output g.split (adjoint T) (i + -a) x
  simpa only [add_assoc,neg_add_cancel,add_zero] using hs

theorem vacuum (hΩ : g.part 0 Ω = Ω) :
    g.select a T Ω = g.part (-a) (T Ω) := by
  simpa only [neg_add_cancel,hΩ] using g.input a T (-a) Ω

theorem adjoint_vacuum (hΩ : g.part 0 Ω = Ω) :
    adjoint (g.select a T) Ω = g.part a (adjoint T Ω) := by
  rw [g.adjoint_eq,g.vacuum _ _ hΩ,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Grading
end
