module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Geometry

/-! # The two parts of a physical report panel

The decision uses cell centers and is made before the private heights
are sampled. A cell can meet the opposite half through another grid,
so both copies of its noise must still be kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics
open scoped ProbabilityTheory ENNReal


section

variable {I : Type} (N : Nets) (ω : Nets.Sample) (c : Site) (L : ℕ) (v : Site)

def inner (i : Nets.Label) : Prop :=
  ‖Grid.embed (center c L v) - N.point ω i‖ < (9 : ℝ) / 5 * width L

open scoped Classical in
def innerRows (j : I → Nets.Label) (A : Finset I) : Finset I :=
  A.filter fun i => inner N ω c L v (j i)

open scoped Classical in
def outerRows (j : I → Nets.Label) (A : Finset I) : Finset I :=
  A.filter fun i => ¬ inner N ω c L v (j i)

variable {N ω c L v} {j : I → Nets.Label} {A : Finset I} {i : I}

open scoped Classical

theorem mem_innerRows : i ∈ innerRows N ω c L v j A ↔ i ∈ A ∧ inner N ω c L v (j i) :=
  Finset.mem_filter

theorem mem_outerRows : i ∈ outerRows N ω c L v j A ↔ i ∈ A ∧ ¬ inner N ω c L v (j i) :=
  Finset.mem_filter

theorem disjoint_rows : Disjoint (innerRows N ω c L v j A) (outerRows N ω c L v j A) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ => (mem_outerRows.mp h₂).2 (mem_innerRows.mp h₁).2

theorem union_rows [DecidableEq I] :
    innerRows N ω c L v j A ∪ outerRows N ω c L v j A = A := by
  ext i
  rw [Finset.mem_union,mem_innerRows,mem_outerRows]
  tauto

variable {r : ℕ} {x : Site}

theorem inner_rows_support (h : ∀ b, N.length b ≤ (3 : ℝ) / 10 * width L)
    (hi : i ∈ innerRows N ω c L v j A) (hx : x ∈ N.footprint r ω (j i)) :
    ‖x - center c L v‖ < 2 * (width L : ℝ) := by
  have hn := (mem_innerRows.mp hi).2
  unfold inner at hn
  rw [← Grid.norm_embed,Grid.embed_sub]
  have hu := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (N.point ω (j i))
    (Grid.embed (center c L v))
  rw [norm_sub_rev (N.point ω (j i))] at hu
  linarith only [hu,hn,(N.mem_footprint.mp hx).2,h (j i).1,N.length_pos (j i).1]

theorem outer_rows_support (h : ∀ b, N.length b ≤ (3 : ℝ) / 10 * width L)
    (hi : i ∈ outerRows N ω c L v j A) (hx : x ∈ N.footprint r ω (j i)) :
    (33 : ℝ) / 20 * width L ≤ ‖x - center c L v‖ := by
  have hn := le_of_not_gt (mem_outerRows.mp hi).2
  rw [← Grid.norm_embed,Grid.embed_sub]
  have hu := norm_sub_le_norm_sub_add_norm_sub (Grid.embed (center c L v)) (Grid.embed x)
    (N.point ω (j i))
  rw [norm_sub_rev (Grid.embed (center c L v)) (Grid.embed x)] at hu
  linarith only [hu,hn,(N.mem_footprint.mp hx).2,h (j i).1]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
