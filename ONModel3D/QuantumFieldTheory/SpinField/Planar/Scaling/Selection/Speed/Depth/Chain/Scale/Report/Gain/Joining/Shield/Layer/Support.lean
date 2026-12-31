module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Inside

/-! Name the complete record of a block, including the underlying
angles. Its subrecords are invariant under substitutions off the
block and are available on any larger block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Raw.Exchange (Access Within beyond patch splice)
open scoped Classical
variable {Λ S H : Finset Site} {I : Type} {A : I → Type} {R Q : Finset I}
    {x y : Draw Λ (∀ i, A i)} {D F : Evidence (∀ i, A i)}

def total (A : I → Type) (S : Finset Site) (R : Finset I) : Evidence (∀ i, A i) where
  pins := S
  code u v := ∀ j ∈ R, u j = v j
  equiv := ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
    fun h g j hj => (h j hj).trans (g j hj)⟩

theorem total_mono (hs : S ⊆ H) (hr : R ⊆ Q) : (total A S R).Adds (total A H Q) :=
  ⟨hs,fun _ _ he _ hi => he _ (hr hi)⟩

theorem total_within (h : D.Adds (total A S R)) : Within (Λ := Λ) D S R := by
  intro u v
  apply h.same
  refine ⟨fun i hi => ?_,fun j hj => (ite_eq_left hj).symm⟩
  rw [Raw.Exchange.spin,ite_eq_left (show i.val ∈ S from hi)]

theorem total_away (h : D.Adds (total A S R)) (hs : S ⊆ Λ)
    (ha : Disjoint S H) (hb : Disjoint R Q) :
    D.Adds (beyond (Λ := Λ) H Q) :=
  h.trans ⟨fun _ hi => mem_sdiff.mpr ⟨hs hi,disjoint_left.mp ha hi⟩,
    fun _ _ he j hj => he j (disjoint_left.mp hb hj)⟩

theorem total_same :
    (total A S R).same x y ↔ (∀ j : ↥Λ, j.val ∈ S → x.1 j = y.1 j) ∧
      ∀ j ∈ R, x.2 j = y.2 j :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

theorem angles_add (hs : S ⊆ D.pins) : (angles (∀ i, A i) S).Adds D :=
  ⟨hs,fun _ _ _ => rfl⟩

theorem joined (h : D.Adds (total A S R)) (g : F.Adds (total A S R)) :
    (D.join F).Adds (total A S R) :=
  ⟨union_subset h.1 g.1,fun _ _ he => ⟨h.2 _ _ he,g.2 _ _ he⟩⟩

theorem angles_unchanged (ha : Disjoint H S) (x y : Draw Λ (∀ i, A i)) :
    (angles (∀ i, A i) H).same x (splice S R x y) := by
  refine angles_same.mpr fun j hj => ?_
  rw [Raw.Exchange.spin,ite_eq_right (disjoint_left.mp ha hj)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
