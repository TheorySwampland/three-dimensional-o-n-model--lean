module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Common

/-! Separate the initial word vector from the later node vector.
Only level zero reads the word, so the remaining factors and every
stopped node can be evaluated using the node vector alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

def pack (x : ↥L.leaf → Word B m) (z : ↥L.nodes → B) : L.Index → B
  | .inl p => x p.1 p.2
  | .inr i => z i

def unpack (L : Experiment.Layout m) (B : Type) :
    ((↥L.leaf → Word B m) × (↥L.nodes → B)) ≃ (L.Index → B) where
  toFun a := pack a.1 a.2
  invFun y := (root y,fun i => y (.inr i))
  left_inv _ := rfl
  right_inv y := funext fun i => by cases i <;> rfl

def first (L : Experiment.Layout m) (z : ↥L.leaf) : ↥L.nodes :=
  ⟨(0,z.val),(L.base z.val).mpr z.property⟩

def cohort (z : ↥L.nodes → B) (i : ↥L.leaf) := z (first L i)

def successor (z : ↥L.nodes → B) (j : ℕ) (v : Site)
    (h : (j+1,v) ∈ L.nodes) : Word B m :=
  fun d => z ⟨(j,L.down j v d),L.closed j v h d⟩

variable [Fintype B]

def laterWeight (K : Rules B m) (z : ↥L.nodes → B) : ↥L.nodes → ℝ
  | ⟨(0,_),_⟩ => 1
  | ⟨(j+1,v),h⟩ => (K j v (successor z j v h)).mass (z ⟨(j+1,v),h⟩)

def startWeight (H : Word B m → Law B) (x : ↥L.leaf → Word B m)
    (z : ↥L.nodes → B) (i : ↥L.nodes) :=
  if hi : i.val.1 = 0 then
    (H (x ⟨i.val.2,(L.base _).mp (by rw [← hi]; exact i.property)⟩)).mass (z i)
  else 1

theorem product_first (H : Word B m → Law B) (x : ↥L.leaf → Word B m)
    (z : ↥L.nodes → B) :
    (∏ i, startWeight H x z i) = (Law.array fun i => H (x i)).mass (cohort z) := by
  change _ = ∏ i, (H (x i)).mass (z (first L i))
  have he : Function.Injective (first L) :=
    fun _ _ h => Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h))
  rw [← prod_subset (subset_univ (univ.image (first L))),prod_image he.injOn]
  · exact prod_congr rfl fun i _ => dite_eq_left rfl
  rintro ⟨⟨_|j,v⟩,hv⟩ _ hn
  · exact (hn (mem_image.mpr ⟨⟨v,(L.base _).mp hv⟩,mem_univ _,rfl⟩)).elim
  exact dite_eq_right (Nat.succ_ne_zero j)

theorem split_term (H : Word B m → Law B) (K : Rules B m)
    (x : ↥L.leaf → Word B m) (z : ↥L.nodes → B) :
    term (fun i => topRule H K i.val) (pack x z) =
      (Law.array fun i => H (x i)).mass (cohort z) * ∏ i, laterWeight K z i := by
  rw [← product_first,← prod_mul_distrib]
  refine prod_congr rfl ?_
  rintro ⟨⟨_|j,v⟩,hv⟩ _
  · simp only [startWeight,laterWeight,mul_one]
    rfl
  simp only [startWeight,dite_eq_right (Nat.succ_ne_zero j),laterWeight,one_mul]
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
