module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement
import Mathlib.Tactic.FinCases

/-! The interior and exterior labels in the five-hole refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart Refinement joint)
open scoped Classical

variable {C X A Y : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X} {p : Chart (Fin 5) A Y}

/-- The large square splits into the two interior squares. -/
def parts : Fin 4 → Set (Fin 5) := ![{0,1},{2},{3},{4}]

variable (r : Refinement q p parts)

def middle (a : A) (x y : Y) : ℕ :=
  label q 0 (r.base a) (r.slot 0 a (fun i => if i.val = 0 then x else y))

def rim (i : Fin 4) (a : A) (x : Y) : ℕ :=
  label q i (r.base a) (r.slot i a (fun _ => x))

theorem measurable_middle :
    Measurable (fun z : A × Y × Y => middle r z.1 z.2.1 z.2.2) := by
  refine (measurable_label q 0).comp
    ((r.measurable_base.comp measurable_fst).prodMk ((r.measurable_slot 0).comp
      (measurable_fst.prodMk (Measurable.of_eval fun i => ?_))))
  change Measurable (fun p : A × Y × Y => if i.val = 0 then p.2.1 else p.2.2)
  by_cases hi : i.val = 0
  · simpa only [hi,ite_true] using
      (measurable_snd.fst : Measurable fun z : A × Y × Y => z.2.1)
  · simpa only [hi,ite_false] using
      (measurable_snd.snd : Measurable fun z : A × Y × Y => z.2.2)

theorem measurable_rim (i : Fin 4) : Measurable (fun z : A × Y => rim r i z.1 z.2) :=
  (measurable_label q i).comp ((r.measurable_base.comp measurable_fst).prodMk
    ((r.measurable_slot i).comp (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd))))

theorem refined_numbers (a : A) (x : Fin 5 → Y) :
    numbers q (r.base a) (r.map (a,x)).2 =
      ![middle r a (x 0) (x 1),rim r 1 a (x 2),rim r 2 a (x 3),rim r 3 a (x 4)] := by
  have hr (i : Fin 4) (j : Fin 5) (h : parts i = {j}) :
      numbers q (r.base a) (r.map (a,x)).2 i = rim r i a (x j) := by
    have h' : (fun k : parts i => x k.val) = fun _ => x j := by
      funext k
      exact congrArg x (show k.val = j by simpa only [h,mem_singleton_iff] using k.property)
    change label q i (r.base a) (r.slot i a (fun k => x k.val)) = _
    rw [h']
    rfl
  funext i
  fin_cases i
  · have h' : (fun k : parts 0 => x k.val) = fun k => if k.val = 0 then x 0 else x 1 := by
      funext k
      have hk : k.val ∈ ({0,1} : Set (Fin 5)) := k.property
      rcases hk with hk|hk
      · simp [hk]
      · simp [show k.val = 1 from hk]
    change label q 0 (r.base a) (r.slot 0 a (fun k => x k.val)) = _
    rw [h']
    rfl
  · exact hr 1 2 rfl
  · exact hr 2 3 rfl
  · exact hr 3 4 rfl

/-- Refining the common exterior does not remove an old outer atom. -/
theorem rim_visible (i : Fin 4) (j : Fin 5) (hi : parts i = {j}) :
    ∀ᵐ a ∂p.base, ∀ l : Atom (fun k => q.slot k (r.base a)) (fun k => label q k (r.base a)) i,
      0 < p.slot j a {x | rim r i a x = l.val} := by
  filter_upwards [r.visible i (by rw [hi,ncard_singleton])] with a ha
  intro l
  let k : parts i := ⟨j,by rw [hi]; simp⟩
  let S := {x | label q i (r.base a) x = l.val}
  have hs : MeasurableSet S :=
    measurableSet_eq_fun (measurable_slot q _ _) measurable_const
  have hp := ha S hs l.property
  have hm : MeasurableSet {x | rim r i a x = l.val} :=
    measurableSet_eq_fun (measurable_rim r i).of_uncurry_left measurable_const
  have he := (measurePreserving_eval (fun t : parts i => p.slot t.val a) k).measure_preimage
    hm.nullMeasurableSet
  refine hp.trans_le (le_trans ?_ he.le)
  apply measure_mono
  intro y hy
  have heq : (fun _ : parts i => y k) = y := by
    funext t
    have ht : t.val = j := by simpa only [hi,mem_singleton_iff] using t.property
    exact congrArg y (Subtype.ext ht.symm)
  change label q i (r.base a) (r.slot i a (fun _ => y k)) = l.val
  rw [heq]
  exact hy

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
