module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Discrete.Definition

/-! The measurable support table of the four-hole chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart combine joint)
open scoped Classical

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    (q : Chart (Fin 4) C X)

/-- The conditions used from the four-hole chart. -/
structure Sections : Prop where
  positive : ∀ i, q.Positive {i}
  remaining : ∀ i, q.Positive ({i} : Set (Fin 4))ᶜ
  slices : ∀ I : Set (Fin 4), I.Nonempty → Iᶜ.Nonempty → q.Slices I

def numbers (c : C) (x : Fin 4 → X) : Quad := fun i => label q i c (x i)

theorem measurable_numbers :
    Measurable fun z : C × (Fin 4 → X) => numbers q z.1 z.2 :=
  Measurable.of_eval fun i => (measurable_label q i).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Each entry is determined by the mass of a single discrete rectangle. -/
def table (c : C) (v : Quad) : Bool :=
  decide (0 < joint q.slot c {y | (c,y) ∈ q.event ∧ numbers q c y = v})

theorem table_iff (c : C) (v : Quad) :
    table q c v = true ↔
      0 < Measure.pi (fun i => q.slot i c) {y | (c,y) ∈ q.event ∧ numbers q c y = v} :=
  decide_eq_true_iff

theorem measurable_table : Measurable (table q) := by
  apply Measurable.of_eval
  intro v
  apply measurable_to_bool
  have hs := q.measurable.inter (measurableSet_eq_fun (measurable_numbers q) (measurable_const (a:=v)))
  have hm := measurableSet_lt (measurable_const (a:=0))
    (Kernel.measurable_kernel_prodMk_left (κ := joint q.slot) hs)
  convert hm using 1
  ext c
  exact table_iff q c v

theorem measurable_slot (c : C) (i : Fin 4) : Measurable (label q i c) :=
  (measurable_label q i).of_uncurry_left

theorem singleton_atoms (h : Sections q) :
    ∀ᵐ c ∂q.base, ∀ i, SingletonAtoms (fun k => q.slot k c) (fun k => label q k c)
      (Prod.mk c ⁻¹' q.event) i := by
  refine ae_all_iff.mpr fun i => ?_
  have hi : ({i} : Set (Fin 4))ᶜ.Nonempty := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,hj⟩
  exact label_fiber q i (h.slices _ hi (by rw [compl_compl]; exact singleton_nonempty _))
    (h.remaining i) (h.positive i)

theorem table_match (h : Sections q) :
    ∀ᵐ c ∂q.base, ∀ᵐ x ∂Measure.pi (fun i => q.slot i c),
      (c,x) ∈ q.event ↔ table q c (numbers q c x) = true := by
  filter_upwards [singleton_atoms q h] with c hc
  have hs (I : Set (Fin 4)) (f : Fintype I) :
      @Measure.pi I (fun _ => X) f _ (fun j : I => q.slot j.val c) =
      Rows (fun k => q.slot k c) I := by
    unfold Rows
    congr 1
    exact Subsingleton.elim _ _
  have hb := block (S := Prod.mk c ⁻¹' q.event) (fun i => q.slot i c) (fun i => label q i c) (measurable_slot q c)
    (q.measurable.preimage (measurable_const.prodMk measurable_id)) (by
      intro i
      dsimp only
      rw [hs {i}, hs ({i} : Set (Fin 4))ᶜ]
      exact hc i)
  filter_upwards [hb] with x hx
  exact hx.trans (table_iff q c (numbers q c x)).symm

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
