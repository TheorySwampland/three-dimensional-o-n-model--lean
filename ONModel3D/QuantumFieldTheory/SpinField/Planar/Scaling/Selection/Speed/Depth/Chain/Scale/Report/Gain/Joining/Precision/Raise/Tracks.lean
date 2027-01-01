module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Entry

/-! Relate the lifted isolated input to the original entry bound locally, without a global truncation assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Calibration.Parent (Entries)
open Slot (Mass)
open Cluster (entry cast_norm)
variable {A : Type} [Fintype A] {t C J : ℝ}
    (d : Entries A F (r*(1/2+δ)) r) (x : Bundle.Pair F u r)

structure Tracks (S : Finset (Finset Site)) (q J : ℝ) : Prop where
  one : 1 ≤ J
  sum : ∀ X ∈ S, Bundle.extend F r g.room X (∑ c, d X c) =
    Bundle.view F u r (q^2) X x.1
  single : ∀ i, {i} ∈ S → ‖x.2 i‖ ≤ J * ‖x.1.1 i‖

theorem tracks {B : Bundle.Activity F u r} {L : Mass F u →L[ℝ] Mass F u}
    (hj : 1 ≤ J) (hl : ‖L‖ ≤ J)
    (hs : ∀ X ∈ S, Bundle.extend F r g.room X (∑ c, d X c) =
      Bundle.view F u r (q^2) X B) :
    Tracks g d (Bundle.duplicate F u r L B) S q J := by
  rw [Bundle.duplicate_apply]
  refine ⟨hj,hs,fun i _ => ?_⟩
  change ‖L (B.1 i)‖ ≤ _
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

variable {g d x} (h : Tracks g d x S q J)
include h

theorem Tracks.view {X : Finset Site} (hX : X ∈ S) :
    ‖Bundle.view F u r (q^2) X x.1‖ ≤ Activity.size (d X) := by
  rw [← h.sum X hX]
  exact ((Bundle.extend F r g.room X).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Bundle.extend_norm g.room)).trans
      (Activity.sum_le _))

theorem Tracks.home (i : Site) (hi : {i} ∈ S) :
    ‖x.1.1 i‖ ≤ Activity.size (d {i}) := by
  have hp := h.view hi
  have he : Bundle.home i (Bundle.view F u r (q^2) {i} x.1) = x.1.1 i := by
    rw [Bundle.view_singleton,Bundle.singleton_apply,Bundle.home_move,Support.toSlot_single]
  rw [← he]
  exact ((Bundle.home i).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Bundle.home_norm _)).trans hp)

theorem Tracks.entry_cost (hX : X ∈ S) (D : Finset (Finset Site)) :
    ‖Cluster.entry F u r q m H D X x‖ ≤ J * Activity.size (d X) := by
  by_cases hi : Register.Isolated m H D X
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hi.1
    rw [Cluster.entry,dite_eq_left hi,cast_norm]
    change ‖Support.toSingle r (x.2 (Register.anchor {i}))‖ ≤ _
    rw [Register.anchor_singleton]
    exact (N.reindex_bound _ _ _).trans ((h.single i hX).trans
      (mul_le_mul_of_nonneg_left (h.home i hX) (zero_le_one.trans h.one)))
  rw [Cluster.entry,dite_eq_right hi,cast_norm]
  exact (h.view hX).trans (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => norm_nonneg _) h.one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
