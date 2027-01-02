module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.District

/-! Move the sole possible near occurrence out of the old magnetic word. The old labels keep their actual multiplicities and their original depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Lag.Puncture (distant others_distant)
open Contact (marks)
open Survey (Index)
open Magnetic.Word.Geometry (scene)
variable {c : Site} {g : ℕ}

theorem removed {p q : List Signal.Mark} {a : Signal.Mark}
    (hs : Survey.Spaced g p) (he : (a::q).Perm p) (ha : ¬ distant g c a) :
    ∀ i : Index q, distant g c (q.get i) := by
  obtain ⟨e,h⟩ := Align.permute he
  have hn : ¬ distant g c (p.get (e 0)) := by rw [h]; exact ha
  intro i
  have ht := others_distant hs hn (e.injective.ne (Fin.succ_ne_zero i))
  rw [h] at ht
  exact ht

theorem away {a : Cut.Atom (Contact.form t)}
    (hs : Survey.Spaced g (marks b t j u)) (ha : a ∈ u)
    (hn : ¬ distant g c (TreeJet.Layout.point b t j a)) :
    ∀ i : Index (marks b t j (u.erase a)), distant g c ((marks b t j (u.erase a)).get i) := by
  refine removed hs ?_ hn
  apply Multiset.coe_eq_coe.mp
  rw [marks,marks,Short.code,Short.code,← Multiset.cons_coe,← Multiset.map_coe,
    ← Multiset.map_coe,Multiset.coe_toList,Multiset.coe_toList]
  exact (Multiset.map_cons (TreeJet.Layout.point b t j) a (u.erase a)).symm.trans
    (congrArg (Multiset.map (TreeJet.Layout.point b t j)) (Multiset.cons_erase ha))

theorem Mixed.remote (h : Mixed (Old b t ε j z R) P w)
    (hs : ∀ u, Ready ε t j u → Survey.Spaced g (marks b t j u)) (c : Site) :
    ∃ u : Words t, Ready ε t j u ∧
      (∀ a ∈ u, R < radius ((lettersAt b t a).1-z)) ∧
      (∀ i : Index (marks b t j u), distant g c ((marks b t j u).get i)) ∧
      ∃ y : Multiset Leg, y.card ≤ P+1 ∧ w = u.map (lettersAt b t)+y := by
  obtain ⟨u,hu,hr,y,hy,hw⟩ := h.old
  by_cases hh : ∀ i : Index (marks b t j u), distant g c ((marks b t j u).get i)
  · exact ⟨u,hu,hr,hh,y,hy.trans (Nat.le_succ _),hw⟩
  obtain ⟨i,hi⟩ := not_forall.mp hh
  let a := Target.atom u i
  have ha : a ∈ u := Target.atom_mem _
  rw [TreeJet.Layout.located hu] at hi
  refine ⟨u.erase a,Align.subword hu (Multiset.erase_le _ _),
    fun _ hq => hr _ (Multiset.mem_of_le (Multiset.erase_le _ _) hq),
    away (hs u hu) ha hi,lettersAt b t a ::ₘ y,?_,?_⟩
  · rw [Multiset.card_cons]
    exact Nat.succ_le_succ hy
  rw [hw,Multiset.add_cons,← Multiset.cons_add,← Multiset.map_cons,Multiset.cons_erase ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
