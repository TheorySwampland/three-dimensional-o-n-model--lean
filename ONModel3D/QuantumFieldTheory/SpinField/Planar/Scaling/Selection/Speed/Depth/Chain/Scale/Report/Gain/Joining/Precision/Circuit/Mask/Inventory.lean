module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Marked

/-! The complete set of used fine slots is unchanged by the simultaneous regrouping and removal of unused ordinary letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask

open Finset Acceleration
open Register (Packet)
open Circuit.Action (Port)
open Board (vacant)
open scoped Classical
variable {H : ℝ} {B X Y V W U : Finset Site} {D E : Finset (Finset Site)}
    {x : Site} {p : Port}

set_option maxHeartbeats 800000
open Roster (ticket rest Ledger)
open Circuit.Action (bundle used)

variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → Finset Site} {R : I → Finset (Finset Site)} {Q : J → Finset Site}
    (h : Ledger U (ticket X A Q))

local notation "A₀" => univ.biUnion A
local notation "R₀" => univ.biUnion R
local notation "Q₀" => univ.biUnion Q

theorem bundle_eq :
    bundle D (vacant X B D) = {Port.old} ∪ part X B D := by
  rw [bundle,part,union_assoc]

theorem remove (V : Finset Site) :
    bundle D (vacant U B D) \ V.image Port.letter =
      bundle D (vacant (U \ V) B D) := by
  rw [bundle_eq,bundle_eq]
  ext p
  cases p <;> simp [and_right_comm,and_assoc]

theorem across (hd : Tracks X B D) (he : Tracks Y ∅ E) :
    Tracks (X ∪ Y) B (D ∪ E) := by
  refine ⟨hd.old.trans subset_union_left,?_,?_⟩
  · rw [union_support]
    exact union_subset_union hd.active he.active
  exact fun A hA => (mem_union.mp hA).elim (hd.inhabited A) (he.inhabited A)

theorem clean (X : Finset Site) : part X ∅ ∅ = X.image Port.letter := by
  simp [part,vacant,Register.support]

theorem loose (q : Disjoint (Register.support D) Y)
    (e : X = Register.support D ∪ Y) :
    part X ∅ D = used D Y := by
  rw [part,used,vacant,empty_union,e,union_sdiff_cancel_left q]

include h in
theorem inventory (hd : Tracks X B D) (he : ∀ i, Tracks (A i) ∅ (R i)) :
    (bundle D (vacant X B D) ∪ (univ.biUnion fun i => part (A i) ∅ (R i))) ∪
        (univ.biUnion fun j => (Q j).image Port.letter) =
      bundle (D ∪ R₀) (vacant U B (D ∪ R₀)) \ (rest U (ticket X A Q)).image Port.letter := by
  have hx := near_far h
  have hy : Disjoint (X ∪ A₀) Q₀ := disjoint_union_left.mpr ⟨near_idle h,far_idle h⟩
  rw [remove,cover h,bundle_eq,bundle_eq,merge he (far_apart h),plain,union_assoc,
    union_assoc,← union_assoc (part X B D),combine hd (together he) hx,← clean Q₀,
    combine (across hd (together he)) (empty Q₀) hy,union_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask
end
