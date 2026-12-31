module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Children
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Shadows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot

/-! Descend along the actual daughter map. Equal-level ancestors of
a given row are unique in a separated layout, even if the rows
outside the central chart are not named by Euclidean coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {m k : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {i j x : L.Index}

theorem mother_unique (hl : L.Separate) {a b : ↥L.nodes} {d e : ↥(box m)}
    (h : daughter L a d = daughter L b e) : a = b := by
  have he := (daughter_level a d).symm.trans
    ((congrArg (fun x => L.level x + 1) h).trans (daughter_level b e))
  rcases a with ⟨⟨i,y⟩,hy⟩
  rcases b with ⟨⟨j,z⟩,hz⟩
  change i+1 = j+1 at he
  obtain rfl := Nat.succ.inj he
  cases i with
  | zero =>
    have hu : y = z := congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj h))
    subst z
    rfl
  | succ i =>
    have hu : L.down i y d = L.down i z e :=
      congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj h))
    obtain rfl := (hl i y z hy hz d e hu).1
    rfl

inductive Descends (L : Experiment.Layout m) (i : L.Index) : L.Index → Prop
  | first : Descends L i i
  | step {z : ↥L.nodes} (d : ↥(box m)) (h : Descends L i (.inr z)) :
      Descends L i (daughter L z d)

theorem Descends.bound (h : Descends L i x) : L.level x ≤ L.level i := by
  induction h with
  | first => exact le_rfl
  | @step z d _ ih => have := daughter_level z d; omega

theorem Descends.same (h : Descends L i x) (hl : L.level i = L.level x) : i = x := by
  cases h with
  | first => rfl
  | @step z d h =>
    have := daughter_level z d
    have := h.bound
    omega

theorem Descends.unique (hl : L.Separate) (hi : Descends L i x)
    (hj : Descends L j x) (he : L.level i = L.level j) : i = j := by
  induction hi with
  | first => exact (hj.same he.symm).symm
  | @step z d hu ih =>
    generalize hx : daughter L z d = y at hj
    cases hj with
    | first =>
      have := hu.bound
      have := daughter_level z d
      have := congrArg L.level hx
      omega
    | @step w e hw =>
      obtain rfl := mother_unique hl hx
      exact ih hw

def below (L : Experiment.Layout m) (i : L.Index) :=
  univ.filter (Descends L i)

theorem below_closed (L : Experiment.Layout m) (i : L.Index) : Closed (below L i) :=
  fun _ hz d => mem_filter.mpr ⟨mem_univ _,.step d (mem_filter.mp hz).2⟩

theorem below_apart (hl : L.Separate) (he : L.level i = L.level j) (hn : i ≠ j) :
    Disjoint (below L i) (below L j) :=
  disjoint_left.mpr fun _ hi hj =>
    hn (Descends.unique hl (mem_filter.mp hi).2 (mem_filter.mp hj).2 he)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
