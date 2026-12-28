module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Pull
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Scale

/-! Both word comparisons pass to a single subsequence of actual
lattice laws, with a common unit for the two signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word

open Critical NonGaussian Filter Collision
open FirstZero (RegularLaw Label table)
open Collision.Group.Word (Bound)

variable {μ : FieldLaw 2} {I : Type}

structure Source (μ : FieldLaw 2) : Prop where
  regular : RegularLaw μ
  group : ∀ p n a b : List Label, a.length = b.length → Bound (table μ) p n a b

private theorem windows (p : List Label) : Windows (p.map Subtype.val) := by
  intro x hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
  exact f.property

theorem Source.lattice {ν : State} {S : LatticeFamily} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (z : UnitFn) (d : Spacing) : Source (law ν S z d) where
  regular := FirstZero.law_regular hν hS z d
  group p n a b he :=
    Bound.pull Subtype.val (law_group hν hS z d (windows p) (windows n)
      (windows a) (windows b) (by simpa only [List.length_map] using he))

theorem Source.of_limit {ι : Type} {L : Filter ι} [L.NeBot] {X : ι → FieldLaw 2}
    (h : ∀ i, Source (X i)) (hl : HasFieldLimit L X μ) : Source μ where
  regular := RegularLaw.of_limit (fun i => (h i).regular) hl
  group p n a b he :=
    Bound.of_tendsto (L := L) (A := fun i => table (X i))
      (Eventually.of_forall fun i => (h i).group p n a b he)
      (fun u v => tendsto_moment hl (u.map Subtype.val) (v.map Subtype.val))

theorem Source.subsequence {ν : State} {S : LatticeFamily} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) {z : ℕ → UnitFn} {a : ℕ → Spacing}
    (hl : HasFieldLimit atTop (fun i => law ν S (z i) (a i)) μ) : Source μ :=
  Source.of_limit (fun i => Source.lattice hν hS (z i) (a i)) hl

/-- Label-dependent scaling commutes with deleting an occurrence
because the same multiplier is used for both signs. -/
def weighted (μ : FieldLaw 2) (f : I → Label) (w : I → ℝ) : Stable.Data I :=
  Stable.scaled (fun p n => table μ (p.map f) (n.map f)) w w

theorem Source.result (h : Source μ) (f : I → Label) {w : I → ℝ} (hw : 0 ≤ w) :
    Stable.Result (weighted μ f w) :=
  (h.regular.stable.pullPair f f).scale w w hw hw

theorem Source.bound (h : Source μ) (f : I → Label) {w : I → ℝ} (hw : 0 ≤ w)
    (p n a b : List I) (he : a.length = b.length) : Bound (weighted μ f w) p n a b :=
  (Bound.pull f (h.group (p.map f) (n.map f) (a.map f) (b.map f)
    (by simpa only [List.length_map] using he))).scale w hw

theorem weighted_pair (μ : FieldLaw 2) (f : I → Label) (w : I → ℝ) (i j : I) :
    (weighted μ f w [i] [j]).re = w i * w j * (moment μ [(f i).val] [(f j).val]).re := by
  simp only [weighted, Stable.scaled, table, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Complex.re_ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
