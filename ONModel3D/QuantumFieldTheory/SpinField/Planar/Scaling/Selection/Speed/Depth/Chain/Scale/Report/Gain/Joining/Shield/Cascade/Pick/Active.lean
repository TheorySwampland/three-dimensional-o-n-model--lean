module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort

/-! Only nonempty chains are retained. Both the count and the product are unchanged by this partition. -/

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

def active (S : Finset (Position d)) : Finset I := S.image Sigma.fst

def row (S : Finset (Position d)) (i : I) := univ.filter fun k : Fin (d i) => Sigma.mk i k ∈ S

theorem present (i : ↥(active S)) : 0 < (row S i.val).card := by
  rcases i with ⟨i,hi⟩
  obtain ⟨⟨v,k⟩,hk,rfl⟩ := mem_image.mp hi
  exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩

theorem partition (S : Finset (Position d)) : (active S).sigma (row S) = S := by
  ext ⟨i,k⟩
  rw [mem_sigma, row,mem_filter]
  exact ⟨fun h => h.2.2, fun h => ⟨mem_image.mpr ⟨⟨i,k⟩,h,rfl⟩,mem_univ _,h⟩⟩

theorem count (S : Finset (Position d)) :
    ∑ i : ↥(active S), (row S i.val).card = S.card := by
  refine ((active S).sum_attach (fun i => (row S i).card)).trans ?_
  rw [← card_sigma,partition]

theorem combined (S : Finset (Position d)) (g : Position d → ℝ) :
    ∏ i : ↥(active S), ∏ k ∈ row S i.val, g ⟨i.val,k⟩ = ∏ z ∈ S, g z := by
  refine ((active S).prod_attach (fun i => ∏ k ∈ row S i, g ⟨i,k⟩)).trans ?_
  exact (prod_sigma (active S) (row S) g).symm.trans
    (congrArg (fun s => ∏ z ∈ s, g z) (partition S))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick
end
