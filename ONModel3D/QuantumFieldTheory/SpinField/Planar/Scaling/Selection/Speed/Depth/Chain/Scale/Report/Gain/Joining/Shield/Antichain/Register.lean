module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Reserved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Contact

/-! Charge a stopped letter at its own level and carry it to later registers. No descendants are charged before their own stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop


open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

def sites (A : Finset L.Index) (j : ℕ) :=
  (A.filter fun i => L.level i = j+1).image L.slot

theorem sites_iff (z : Site) : z ∈ sites A j ↔
    ∃ i : ↥L.nodes, Sum.inr i ∈ A ∧ i.val = (j,z) := by
  constructor
  · intro hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    obtain ⟨ha,hi⟩ := mem_filter.mp hx
    cases x with
    | inl x => exact Nat.noConfusion hi
    | inr i => exact ⟨i,ha,Prod.ext (Nat.succ.inj hi) he⟩
  rintro ⟨i,hi,he⟩
  refine mem_image.mpr ⟨Sum.inr i,mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · exact congrArg (fun z : ℕ × Site => z.1+1) he
  exact congrArg Prod.snd he

def rolling (A : Finset L.Index) : ℕ → Finset Site
  | 0 => ∅
  | j+1 => (rolling A j ∪ sites A j).image (index 0 m)

def register (A : Finset L.Index) : Register Site where
  stops := sites A
  old := rolling A
  added _ := ∅
  parent _ := index 0 m
  empty := rfl
  step j := by
    ext x
    simp only [rolling,mem_union,mem_image,notMem_empty,or_false]

theorem price (A : Finset L.Index) (n : ℕ) :
    (register A).count n 0 ≤ A.card := by
  rw [Register.first]
  calc
    _ ≤ ∑ j ∈ range n, (A.filter fun i => L.level i = j+1).card :=
      sum_le_sum fun _ _ => card_image_le
    _ = ∑ i ∈ A, ∑ j ∈ range n, if L.level i = j+1 then 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _ ∈ A, 1 := by
      refine sum_le_sum fun i _ => ?_
      cases hx : L.level i with
      | zero => simp
      | succ j => simp only [Nat.succ_inj,sum_ite_eq]; split <;> simp
    _ = A.card := by simp

theorem reserved (h : Cluster L ℓ N A l) :
    A.card ≤ (names L ℓ l A).card := by
  refine card_le_card_of_injOn (fun x => (L.level x,L.slot x)) ?_ ?_
  · intro x hx
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr
      ⟨L.level x,mem_Icc.mpr ⟨le_rfl,h.levels x hx⟩,
        Prod.ext rfl (mem_tile.mp (Shield.Lattice.position_mem L ℓ x))⟩⟩
  exact fun _ _ _ _ he => L.slot_unique (congrArg Prod.fst he) (congrArg Prod.snd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
