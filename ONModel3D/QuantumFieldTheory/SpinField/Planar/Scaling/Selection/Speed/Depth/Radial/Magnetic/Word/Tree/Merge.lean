module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Expectation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Combine the readings on the child walls into a single reading at
the parent. The same constant counts branches at each merge and at
the final expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}

abbrev Family (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) :=
  ∀ i, Test (exitAt R T B x i)

def kids (A : ℝ) (B : ℕ) (x : Data s) (i : Branch s) :=
  Forest.children A B x univ (some i)

def roots (A : ℝ) (B : ℕ) (x : Data s) := Forest.roots A B x univ

def offset (T : ℝ) (x : Data s) (i j : Branch s) := anchor T x j - anchor T x i

def merge (h : Fits R T A B x) (i : Branch s) (X : Family R T B x) :
    Test (entry R T B x i) :=
  ⟨fun σ => ∏ j ∈ kids A B x i, (X j).val (StatisticalMechanics.shift (offset T x i j) σ),
    Box.bounded_product _ (f := fun j => (X j).val ∘ StatisticalMechanics.shift (offset T x i j))
      (fun j _ => (X j).property.1.translate _),by
    intro σ τ he
    refine prod_congr rfl fun j hj => ?_
    have hu : StatisticalMechanics.move (offset T x i j) (box (exitAt R T B x j)) ⊆
        box (entry R T B x i) := (Box.move_box_mono _ (by omega)).trans
          ((h.subset hj).trans (Critical.Cut.box_subset (Nat.sub_le _ _)))
    exact ((shift_dependsOn (X j).property.2 (offset T x i j)).mono (coe_subset.mpr hu)) he⟩

theorem merge_congr (h : Fits R T A B x) (i : Branch s) {X Y : Family R T B x}
    (he : ∀ j ∈ kids A B x i, X j = Y j) : merge h i X = merge h i Y := by
  apply Subtype.ext
  funext σ
  exact prod_congr rfl fun j hj => congrArg (fun z : Test (exitAt R T B x j) =>
    z.val (StatisticalMechanics.shift (offset T x i j) σ)) (he j hj)

def expectation (ν : Collision.State) (A : ℝ) (X : Family R T B x) : ℝ :=
  ∫ σ, ∏ i ∈ roots A B x, (X i).val (StatisticalMechanics.shift (anchor T x i) σ) ∂ν.toMeasure

def cost (X : Family R T B x) (i : Branch s) : ℝ :=
  prediction (X i).val (exitAt R T B x i)

theorem cost_nonneg (X : Family R T B x) (i : Branch s) : 0 ≤ cost X i :=
  prediction_nonneg _ _

/-- Uniformity includes the empty forest and the empty family of children. -/
theorem merge_cost : ∃ C ≥ (1:ℝ),
    ∀ {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
      (h : Fits R T A B x) (X : Family R T B x),
    (∀ i, prediction (merge h i X).val (entry R T B x i) ≤
      C^(kids A B x i).card * ∏ j ∈ kids A B x i, cost X j) ∧
    ∀ {ν : Collision.State}, IsFreeBoundaryState betaChi ν →
      |expectation ν A X| ≤ C^(roots A B x).card * ∏ j ∈ roots A B x, cost X j := by
  obtain ⟨C,hC,h₁⟩ := Box.prediction_product
  obtain ⟨D,hD,h₂⟩ := Box.expectation_product
  refine ⟨max C D,hC.trans (le_max_left C D),?_⟩
  intro s B R A T x h X
  constructor
  · intro i
    have hb := h₁ (kids A B x i) (offset T x i) (exitAt R T B x) (h.entry_pos i)
      (fun j _ => h.exit_pos j) (h.disjoint (some i) (anchor T x i)) (fun _ hj => h.subset hj)
      (fun j => (X j).val) (fun j _ => (X j).property.1) (fun j _ => (X j).property.2)
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hC)
      (le_max_left C D) _) (prod_nonneg fun _ _ => prediction_nonneg _ _))
  intro ν hν
  have hd := h.disjoint none 0
  simp only [sub_zero] at hd
  have hb := h₂ hν (roots A B x) (anchor T x) (exitAt R T B x) (fun i _ => h.exit_pos i)
    hd (fun i => (X i).val) (fun i _ => (X i).property.1) (fun i _ => (X i).property.2)
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hD)
    (le_max_right C D) _) (prod_nonneg fun _ _ => prediction_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
