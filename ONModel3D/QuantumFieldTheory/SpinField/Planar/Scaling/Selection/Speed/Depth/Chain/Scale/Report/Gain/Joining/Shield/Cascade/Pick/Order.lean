module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick.Active

/-! List the selected radii from the inside out, allowing gaps in a chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick

open Critical MeasureTheory Finset
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open Radial.Magnetic.Word.Restore.Product (Position Spot Wide reach reach_pos reach_le)
open scoped Classical

local notation "Φ" => Field 2

variable {I : Type} {d : I → ℕ} {S : Finset (Position d)} {t : ℝ}
    {p : I → Spot} {R : Position d → Spacing} {f : Position d → Φ → ℝ}

def index (i : ↥(active S)) (j : ℕ) : Fin (d i.val) :=
  (row S i.val).orderEmbOfFin rfl (Fin.rev ⟨j % (row S i.val).card,Nat.mod_lt _ (present i)⟩)

def pick (i : ↥(active S)) (j : ℕ) : Position d := ⟨i.val,index i j⟩

theorem selected (i : ↥(active S)) (j : ℕ) : pick i j ∈ S :=
  (mem_filter.mp ((row S i.val).orderEmbOfFin_mem rfl
    (Fin.rev ⟨j % (row S i.val).card,Nat.mod_lt _ (present i)⟩))).2

theorem successive (i : ↥(active S)) (j : ℕ) (hj : j+1 < (row S i.val).card) :
    index i (j+1) < index i j := by
  apply ((row S i.val).orderEmbOfFin rfl).strictMono
  apply Fin.rev_lt_rev.mpr
  change j % _ < (j+1) % _
  rw [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (show j < (row S i.val).card by omega)]
  exact Nat.lt_succ_self _

theorem scanned (i : ↥(active S)) (g : Position d → ℝ) :
    ∏ j ∈ range (row S i.val).card, g (pick i j) =
      ∏ k ∈ row S i.val, g ⟨i.val,k⟩ := by
  let a := row S i.val
  let q (j : Fin a.card) := a.orderEmbOfFin rfl j.rev
  have hq : univ.image q = a := by
    ext k
    constructor
    · intro hk
      obtain ⟨j,_,rfl⟩ := mem_image.mp hk
      exact a.orderEmbOfFin_mem rfl _
    intro hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((a.image_orderEmbOfFin_univ rfl).symm ▸ hk :
        k ∈ univ.image (a.orderEmbOfFin rfl))
    exact mem_image.mpr ⟨j.rev,mem_univ _,by simp [q]⟩
  have hinj : Function.Injective q := fun _ _ h =>
    Fin.rev_injective ((a.orderEmbOfFin rfl).injective h)
  have he := prod_image (f := fun k => g ⟨i.val,k⟩) hinj.injOn (s := univ)
  rw [hq] at he
  rw [← Fin.prod_univ_eq_prod_range (fun j => g (pick i j))]
  refine Eq.trans ?_ he.symm
  refine prod_congr rfl fun j _ => ?_
  simp [pick,index,Nat.mod_eq_of_lt j.isLt,q,a]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick
end
