module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.View

/-! The same report projection is used on the full batch and on a
single selected box. A terminal atom sees the complete private
history after its stop and only a letter at the stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {T B U Y : Type} {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {b : U → B} {J : Finset T}

def senses (b : U → B) (A S : Finset L.Index) (f : L.State B U → Y) :=
  ∀ x y, stopped A b x = stopped A b y → (∀ i ∈ S, x i = y i) → f x = f y

def reads (b : U → B) (W : Finset L.Index) (q : ℕ) (f : L.State B U → Y) :=
  ∀ x y, (∀ j ∈ W, L.level j = q → extract b x j = extract b y j) →
    (∀ j ∈ W, q < L.level j → x j = y j) → f x = f y

namespace Slice

variable (F : Slice L J) {f : T → L.State B U → Y}

def one (i : T) (hi : i ∈ J) : Slice L {i} where
  marks := F.marks
  cut := F.cut
  closed j hj := F.closed j ((singleton_subset_iff.mpr hi) hj)
  separate := F.separate.mono (show (({i} : Finset T) : Set T) ⊆ (J : Set T) from
    (singleton_subset_iff.mpr hi : ({i} : Finset T) ⊆ J))

theorem one_after (i : T) (hi : i ∈ J) : (F.one i hi).after ⊆ F.after := by
  intro j hj
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨a,(singleton_subset_iff.mpr hi) ha,h⟩

theorem reads_one {i : T} (hi : i ∈ J)
    (h : reads b (F.marks i) (F.cut i) (f i)) :
    senses b F.bottom F.after (f i) := by
  intro x y he hu
  refine h _ _ ?_ ?_
  · intro j hj hc
    exact congrFun he ⟨j,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,hc⟩⟩⟩
  intro j hj hc
  exact hu j (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,hc⟩⟩)

theorem reads_all (h : ∀ i ∈ J, reads b (F.marks i) (F.cut i) (f i)) :
    senses b F.bottom F.after (vector f J) :=
  fun x y he hu => funext fun i => F.reads_one (f := f) i.property (h i i.property) x y he hu

end Slice

theorem Shared.mono [Fintype B] {r r' : Experiment.Rows L B} (h : Shared r r' S) (ha : A ⊆ S) :
    Shared r r' A := fun i z h' hi => h i z h' (ha hi)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
