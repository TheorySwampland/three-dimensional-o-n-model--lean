module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Atom

/-! A singleton has one occupied label, including when that
label is ignored by the original channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Cluster (child Scheme)
open Register (Packet)
open Precision.Raise (Touched Record word)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    (z : Site) (S : Finset (Grid m)) (i : Grid m) (h : Packet H (child z i)) (a : A)

def labels (a : A) : (A × (Fin (free z S i).card → A)) ≃ Record A h (free z S i) where
  toFun y := (fun _ _ => y.1,y.2)
  invFun x := (word h a x z i,x.2)
  left_inv y := by
    let k : Fin (child z i).card := ⟨0,by simp [child]⟩
    have hk : address z i ∈ Cluster.site h k := by rw [Precision.Raise.site_child]; exact mem_singleton_self _
    exact Prod.ext (occupied_word z S i h a (fun _ _ => y.1,y.2) k ⟨_,hk⟩) rfl
  right_inv x := Prod.ext (funext fun j => funext (occupied_word z S i h a x j)) rfl

variable [Fintype A] (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (d : Entries A F (r*(1/2+δ)) r) (U : A → Slot.Mass F u)
    (K : Word A m → Law A) (c : A)
local notation "J" => Fin (Finset.card (free z S i))

omit [Fintype A] in
theorem raw_label (y : A × (J → A)) :
    raw g l η z S i d U (labels z S i (packet g z i).1 a y) =
      assembly g l η z S i (U ∘ y.2)
        (d {address z i} (fun _ => y.1)) := by
  let V := fun X => d X (fun _ => y.1)
  change stage g η z S i (Precision.Raise.attach g η l.edge (disjoint z S i)
    (Letter.Period.Magnetic.N.product
      (Precision.Raise.active g η (packet g z i).1 d (fun _ _ => y.1))
      (blankRow g l η z S i (U ∘ y.2)))) = _
  rw [active_single]
  exact congrArg (fun q => stage g η z S i (Precision.Raise.attach g η l.edge
    (disjoint z S i) (Letter.Period.Magnetic.N.product q (blankRow g l η z S i (U ∘ y.2)))))
    (deposit_eq (occupied z i).symm V).symm

theorem split_sum :
    old g l η z S i d U a K c =
      ∑ w : J → A, ∑ b : A,
        (K (word (packet g z i).1 a (fun _ _ => b,w) z)).mass c •
        assembly g l η z S i (U ∘ w) (d {address z i} (fun _ => b)) := by
  rw [old,← Equiv.sum_comp (labels z S i (packet g z i).1 a),Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun b _ => by rw [raw_label]; rfl

theorem split_old (p : Law A) :
    old g l η z S i d U a K c =
      old g l η z S i (marked d p) U a K c + old g l η z S i (bare d p) U a K c := by
  rw [split_sum,split_sum,split_sum,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← smul_add,← map_add]
  exact congrArg (fun q => _ • assembly g l η z S i (U ∘ w) q)
    (congrFun (congrFun (separate d p) {address z i}) (fun _ => b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
