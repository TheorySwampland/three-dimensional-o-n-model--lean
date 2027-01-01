module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Stage

/-! Run pairwise disjoint sensing procedures using just one history at their common depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

open History
variable [Nonempty A] {O : I → Type} [∀ i, Fintype (O i)] {a : I → ℕ}
    {U : I → Finset Site}

theorem Sensed.parallel (hc : K.cell.Nonempty)
    (hU : ∀ i, U i ⊆ S) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hb : ∑ i, a i ≤ b) (F : ∀ i, (↥(U i) → A) → O i → ℝ)
    (h : ∀ i, Sensed K (a i) n (F i)) :
    Sensed K b n (S := S) (I := ∀ i, O i) (fun x u => ∏ i, F i (project (hU i) x) (u i)) := by
  induction n generalizing S U O with
  | zero =>
    simp only [Sensed] at h
    choose T ht hk f hf he using h
    have hs : univ.biUnion T ⊆ S := biUnion_subset.mpr fun i _ => (ht i).trans (hU i)
    rw [Sensed]
    refine ⟨_,hs,History.size T a hk hb,_,History.joint T f hf,?_⟩
    funext x u
    exact prod_congr rfl fun i _ => by rw [he i]; rfl
  | succ n ih =>
    let d := fun i => History.stage (h i)
    let T := fun i => (d i).retained
    let R := fun i => (d i).hidden
    let J := fun i => (d i).out
    let _ : ∀ i, Fintype (J i) := fun i => (d i).finite
    have hs : univ.biUnion T ⊆ S :=
      biUnion_subset.mpr fun i _ => (d i).inside.trans (hU i)
    have hr : K.support (univ.biUnion R) ⊆ S :=
      History.support_union K R fun i => (d i).covers.trans (hU i)
    have hp : Pairwise fun i j => Disjoint (R i) (R j) :=
      fun i j hij => disjoint_up hc ((hd hij).mono (d i).covers (d j).covers)
    have hg := ih (O := J) (incl R) hp (fun i => (d i).continuation) (fun i => (d i).sensed)
    rw [Sensed]
    refine ⟨_,hs,History.size T a (fun i => (d i).size) hb,_,hr,(∀ i, J i),inferInstance,_,hg,
      fun j y u => ∏ i, (d i).read (j i) (project (incl T i) y) (u i),
      fun j => History.joint T (fun i => (d i).read (j i)) (fun i => (d i).law _),?_⟩
    funext x u
    let f := fun i (z : ↥(R i) → A) =>
      ∑ j : J i, (d i).continuation z j * (d i).read j (project (incl T i) (project hs x)) (u i)
    refine Eq.trans ?_ ((History.factor K (project hr x) R (incl R) hp f univ).symm.trans ?_)
    · refine prod_congr rfl fun i _ => ?_
      exact (d i).value _ _
    unfold Law.mean
    refine sum_congr rfl fun z _ => congrArg (fun a => (K.block (univ.biUnion R) (project hr x)).mass z * a) ?_
    dsimp only [f]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun j _ => prod_mul_distrib

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
