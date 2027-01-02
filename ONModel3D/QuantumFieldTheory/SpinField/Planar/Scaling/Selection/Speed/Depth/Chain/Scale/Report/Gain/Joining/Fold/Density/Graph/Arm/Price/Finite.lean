module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty

/-! The translated comparison applies to long marked chains with
boundedly many items, without an old chart for their temporary legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point radius)
open Reconcile.Endpoint (length)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ} {t₀ : F.Tone}
    {L : Space Direction →ₗ[Direction] Direction} {O : Multiset Flow.Mark.Leg → Prop}
    {k P m : ℕ} {A B Z : ℝ} {z ξ : Point 2} {a j : ℤ}
    {f : Flow.Family → Direction} {v : Flow.Family} {N : Tuning κ}

local notation "g" => (ξ,F.tone j)

theorem finite (h : Access t₀ b L O P z a B k Z f)
    (hs : v.1 ≠ 0 → ∃ t, Measure.Scope t₀ t z a v A)
    (hP : (v.1 + 3 + length F)*(1+length F) ≤ P)
    (he : F.ends = b.ends) (hf : Fit F) (_hp : Flow.Slot.Placement F (1/3))
    (_hu : Room.Ample F N F.bound) (hc : Room.Terminal F F.bound (v,g))
    (hA : 2 ≤ A) (hB : reserve F * A ≤ B)
    (ha : |(a:ℝ)| ≤ A) (hj : |(j:ℝ)| ≤ A) (hm : (m:ℝ) ≤ A)
    (hz : radius (z + F.period^a • ξ - origin t₀) ≤ Real.exp A) :
    Prices F b L k Z f v g m := by
  have hC (d : ℕ) (hd : d ≤ v.1+1+length F) : (d+2)*(1+length F) ≤ P :=
    (Nat.mul_le_mul_right _ (show d+2 ≤ v.1+3+length F by omega)).trans hP
  have h₀ : Room.Proper F v := ⟨hc.clear.legal,hc.clear.tuned⟩
  have hl (i) : Room.Proper F (inside F g m i) := hc.limb i m
  have alone (i) : testNorm k 1 (observation b F L (inside F g m i) - f (inside F g m i)) ≤ Z :=
    small h he hf (hl i) (hC _ (by have := inside_count F g m i; omega))
      (placed hf hA hB ha hj hm hz i (hl i))
  refine ⟨small h he hf h₀ (hC _ (by omega)) ?_,alone,fun i => ?_⟩
  · intro hv
    obtain ⟨t,ht⟩ := hs hv
    exact ⟨t,widen ht ((le_mul_of_one_le_left (zero_le_two.trans hA) (reserve_one F)).trans hB)⟩
  by_cases hv : v.1 = 0
  · rw [Flow.Joint.Density.vacant_eq hv,Flow.Joint.Density.Annulus.vacant_join]
    exact alone i
  obtain ⟨t,ht⟩ := hs hv
  have hh : Room.Proper F (Flow.join v (inside F g m i)) := hc.joined i m
  refine small h he hf hh (hC _ ?_) (attached hf hA hB ha hj hm hz i ht hh)
  change v.1+(inside F g m i).1 ≤ _
  rw [add_assoc]
  exact Nat.add_le_add_left (inside_count F g m i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
