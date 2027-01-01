module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Opening

/-! Collect every ordered pair of local supports under its union, with overlapping positions counted once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

theorem covering {A : Type*} [AddCommMonoid A] (U : Finset Site)
    (F : Finset Site → Finset Site → A) :
    (∑ Y ∈ U.powerset, ∑ Z ∈ U.powerset, F Y Z) =
    ∑ X ∈ U.powerset, ∑ Y ∈ X.powerset, ∑ Z ∈ X.powerset with Y ∪ Z = X, F Y Z := by
  have hm : ∀ p ∈ U.powerset ×ˢ U.powerset, p.1 ∪ p.2 ∈ U.powerset := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb))
  rw [← sum_product (f := fun p : Finset Site × Finset Site => F p.1 p.2),← sum_fiberwise_of_maps_to (g := fun p => p.1 ∪ p.2) hm]
  refine sum_congr rfl fun X hX => ?_
  have he : ((U.powerset ×ˢ U.powerset).filter fun p => p.1 ∪ p.2 = X) =
      ((X.powerset ×ˢ X.powerset).filter fun p => p.1 ∪ p.2 = X) := by
    ext p
    simp only [mem_filter,mem_product,mem_powerset]
    constructor
    · rintro ⟨_,rfl⟩
      exact ⟨⟨subset_union_left,subset_union_right⟩,rfl⟩
    rintro ⟨⟨h,h'⟩,hh⟩
    exact ⟨⟨h.trans (mem_powerset.mp hX),h'.trans (mem_powerset.mp hX)⟩,hh⟩
  rw [he,sum_filter,sum_product]
  exact sum_congr rfl fun Y _ => (sum_filter ..).symm

def pressure (t : K) (a : Finset Site → K) (U : Finset Site) :=
  ∑ X ∈ U.powerset, t^X.card * a X

def evaluate (t : K) (f : Finset Site → E) (U : Finset Site) :=
  ∑ X ∈ U.powerset, t^X.card • f X

def marginal (t : K) (a : Finset Site → K) (X Y : Finset Site) :=
  ∑ Z ∈ X.powerset with Y ∪ Z = X, t^(Y.card+Z.card-X.card) * a Z

theorem diagonal (t : K) (a : Finset Site → K) (X : Finset Site) :
    marginal t a X X = pressure t a X := by
  rw [marginal,filter_true_of_mem (fun _ h => union_eq_left.mpr (mem_powerset.mp h)),pressure]
  exact sum_congr rfl fun _ _ => by rw [Nat.add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
