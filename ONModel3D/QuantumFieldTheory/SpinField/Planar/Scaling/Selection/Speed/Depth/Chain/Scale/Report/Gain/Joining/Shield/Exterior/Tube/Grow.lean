module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Scale

/-! Add a connected finite extension one site at a time, counting every added site exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Tube

open Finset Network Network.Flow MeasureTheory
open Network.Volume (Space ball_volume unitVolume unitVolume_pos dist_center)
open Acceleration.Support (Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point radius)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} {u r a t : ℝ} {X A W : Finset Site}
    {E : Site → Finset Site} {m : ℕ}

theorem extend_from (P : ℕ → Finset Site → Prop)
    (step : ∀ n W x, x ∈ W.biUnion E → P n W → P (n+1) (insert x W))
    (h : Attached E (X.biUnion E) A) (hx : P m X) : P (m + A.card) (X ∪ A) := by
  induction A using Finset.strongInductionOn generalizing m X with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hne
    · simpa only [card_empty,Nat.add_zero,union_empty] using hx
    obtain ⟨x,ha,hx'⟩ := h A (Subset.refl _) hne
    have he : x ∈ X.biUnion E := hx'.elim id fun ⟨_,hy,hn,_⟩ => (hn hy).elim
    have ht : Attached E ((insert x X).biUnion E) (A.erase x) := by
      intro U hu hu'
      obtain ⟨i,hi,hj⟩ := h U (hu.trans (erase_subset x A)) hu'
      refine ⟨i,hi,?_⟩
      rw [biUnion_insert]
      rcases hj with hi'|⟨j,hj,hne,hij⟩
      · exact .inl (mem_union_right _ hi')
      by_cases heq : j = x
      · subst j
        exact .inl (mem_union_left _ hij)
      exact .inr ⟨j,mem_erase.mpr ⟨heq,hj⟩,hne,hij⟩
    have hs := ih (A.erase x) (erase_ssubset ha) ht (step _ _ _ he hx)
    rw [show m+1+(A.erase x).card = m+A.card by
      have := card_erase_add_one ha
      omega,insert_union,← union_insert,insert_erase ha] at hs
    exact hs

theorem grow (P : ℕ → Finset Site → Prop)
    (h : Attached E (X.biUnion E) A) (hx : P 0 X)
    (step : ∀ n W x, x ∈ W.biUnion E → P n W → P (n+1) (insert x W)) :
    P A.card (X ∪ A) := by
  simpa only [Nat.zero_add] using extend_from P step h hx

def Neighbor (r a : ℝ) (E : Site → Finset Site) :=
  ∀ i j, j ∈ E i → ‖r • embed j - r • embed i‖ ≤ a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Tube
end
