module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Stored

/-! In one generation the active box contains only raw pixel
atoms. Its complete initial record is unchanged by a substitution
of the same prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

theorem bottom (hi : i ∈ group L (source u.val) R) : L.level i = 0 :=
  (mem_group.mp hi).1.trans (Nat.eq_zero_of_le_zero u.property.1)

theorem only_group {u : Query L n ℓ 0 v R o}
    (hi : i ∈ forest L (source u.val) R) : i ∈ group L (source u.val) R := by
  obtain ⟨k,hk,h⟩ := mem_forest.mp hi
  have h₁ := (mem_group.mp hk).1.le.trans u.property.1
  have h₂ : k = i := h.descends.same (le_antisymm (h₁.trans (Nat.zero_le _)) h.descends.bound)
  rwa [← h₂]

theorem access (b : U → B) (J : Evidence (L.State B U))
    (g : Scene L ℓ 0 v R o σ) (d : ℕ) (mask : Issue L s.length → Prop)
    (u : Query L s.length ℓ 0 v R o) :
    let q := addPins σ J (g.dossier d mask u)
    Raw.Exchange.Access (Λ := L.region) J (q.known σ b s) q.raw q.tree := by
  let q := addPins σ J (g.dossier d mask u)
  constructor
  · intro j hj he
    obtain ⟨i,hi,hp⟩ := mem_patch.mp hj
    have hl := bottom (u := u) hi
    rcases i with p|z
    · have hq : j.val ∈ σ p := by
        rw [g.pins_eq u.property (forest_contains _ _ _ hi)]
        exact hp
      exact mem_biUnion.mpr ⟨.inl p,(stored ..).mpr (.inr ⟨hi,j.val,hq,he⟩),hq⟩
    exact (Nat.succ_ne_zero _ hl).elim
  intro x y he
  have ht : Raw.Exchange.patch q.tree x.2 y.2 = x.2 := by
    funext i
    by_cases hi : i ∈ q.tree
    · have hm := only_group (u := u) hi
      have hl := bottom (u := u) hm
      rcases i with p|z
      · exact (ite_eq_left hi).trans (congrFun he.2.1 ⟨.inl p,hm⟩).symm
      exact (Nat.succ_ne_zero _ hl).elim
    exact ite_eq_right hi
  change J.code x.2 (Raw.Exchange.patch q.tree x.2 y.2)
  rw [ht]
  exact J.equiv.refl _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
