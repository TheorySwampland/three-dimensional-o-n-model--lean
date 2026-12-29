module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Face

/-! A joint right record can be grouped into the right row and an
exterior column. This preserves the entire one-sided redraw error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Matrix MeasureTheory UniqueCFT.Entropy
open Plane (block layer)
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell cells measurable_cell)
open Redraw (redrawLeft)

variable {X U Y Z I : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [DecidableEq U] [DecidableEq I] {μ : Measure Config} [IsFiniteMeasure μ]

theorem left_joint (r : Config → X) {g : Config → Y} (hg : Measurable g)
    (a : X → I) {p : X × Y → ℝ}
    (hp : ∀ x y, μ.real (cell r x ∩ cell g y) = p (x,y)) :
    left μ r g a = ∑ x, |p x - redrawLeft a (fun u => ∑ v, p (u,v)) p x| := by
  have hm : (fun u => μ.real (cell r u)) = (fun u => ∑ v, p (u,v)) := by
    funext u
    have h := cells (μ := μ.restrict (cell r u)) hg (integrable_const (1 : ℝ))
    simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply (measurable_cell hg _),
      Set.inter_comm _ (cell r u), hp] at h
    exact h
  unfold left
  simp only [hm,hp]

theorem left_matrix {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (r : Config → X × U) {g : Config → (Y × V) × Z} (hg : Measurable g)
    (a : X × U → I) {P : Matrix ((X × U) × (Y × V)) Z ℝ}
    (hP : ∀ x y z, μ.real (cell r x ∩ cell g (y,z)) = P (x,y) z) :
    left μ r g (Label.tag a) = Label.leftError a P := by
  let p (w : (X × U) × (Y × V) × Z) := P (w.1,w.2.1) w.2.2
  have hu : (fun x => ∑ v, p (x,v)) = Label.left P := by
    funext x
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [left_joint r hg _ (p := p) (fun x y => hP x y.1 y.2), hu, Label.leftError,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun z _ => (Fintype.sum_prod_type_right
    (fun w => |P w z - redrawLeft (Label.tag a) (Label.left P) (P.col z) w|)).symm

variable {A B P Q : Finset Sweep.Site}

theorem left_plane (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hb : B ⊆ Q)
    (hd : Disjoint P Q) (n m : ℕ) (a : Head A P m → I) :
    left ν.toMeasure (head A P m) (rest B P Q n m) (Label.tag a) =
      Label.leftError a (Label.Plane.array (Plane.data ν) (block m (layer n))
        (Plane.block_mono le_rfl ha) (Plane.block_mono le_rfl hb) (Plane.block_disjoint m hd)) := by
  refine left_matrix _ (measurable_rest _ _ _ _ _) _ ?_
  intro x y z
  rw [← rows_probability]
  congr 1
  ext σ
  simp only [cell, Set.mem_ofPred_eq, Set.mem_inter_iff, rest, Prod.mk.injEq,
    rows, head, rim, and_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
