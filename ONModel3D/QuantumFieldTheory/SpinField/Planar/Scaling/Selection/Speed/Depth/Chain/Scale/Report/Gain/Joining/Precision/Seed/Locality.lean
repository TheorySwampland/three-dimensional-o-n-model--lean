module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Relocation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Unmarked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Insertion

/-! On a graph supported by the updated record, forgetting the position
commutes with translation. Localization discards everything else. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration
open Acceleration.Support (Fiber slide measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
  {η θ : Wide} {x y z : Site}

open Acceleration.Start (Token tag chart carry relay carry_tag carry_chart Insertion)

namespace Bare

theorem valid_position (e : Register.shift z X = Y) (U : Finset Site)
    (p : Site × Fiber F u r X) (hp : p.2 ∈ valid (track U p).1) :
    (position e p).2 ∈ valid (track (Register.shift z U) (position e p)).1 := by
  rw [track_position]
  refine ⟨e ▸ Register.shift_subset z hp.1, ?_⟩
  exact (slide (F := F) (u := u) (r := r) (X := (track U p).1) (z := z)
    rfl ⟨p.2.val, hp.2⟩).property

theorem restrict_position (e : Register.shift z X = Y) (U : Finset Site)
    (p : Site × Fiber F u r X) (hp : p.2 ∈ valid (track U p).1) :
    restrict (track (Register.shift z U) (position e p)) =
      carry e (restrict (track U p)) := by
  have ht : (track (Register.shift z U) (position e p)).2 ∈
      valid (track (Register.shift z U) (position e p)).1 := valid_position e U p hp
  change (track U p).2 ∈ valid (track U p).1 at hp
  rw [restrict, dite_eq_left ht, restrict, dite_eq_left hp]
  exact Subtype.ext (Prod.ext (track_position e U p) rfl)

variable {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}

theorem Located.relocate (hd : D.Located) (e : Register.shift z X = Y) :
    (D.relocate e).Located := by
  intro a i w f hf
  change N.eval _ (D.run a i (chart (carry (back e) w)))
    (N.pre (position e) (measurable_position e) f) = 0
  apply hd a i (carry (back e) w)
  intro p hp
  rw [N.pre_apply]
  apply hf
  have ht := valid_position e _ p hp
  rw [carry_tag, show Register.shift z (Register.shift (-z) (tag w)) = tag w by
    simpa only [neg_neg] using Register.shift_cancel (-z) (tag w)] at ht
  exact ht

theorem Covariant.unmarked {e : Register.shift z X = Y} (h : Covariant e D E)
    (hd : D.Located) : Insertion.Covariant e D.unmarked E.unmarked := by
  intro a _ _ i w
  apply N.ext
  intro f
  simp only [Bare.unmarked, reduce, visit, mark, carry_tag, carry_chart, h a i,
    relay, N.eval_reindex]
  rw [← sub_eq_zero, ← map_sub]
  apply hd a i w
  intro p hp
  have sub (k l : Table.Map (Site × Fiber F u r X)) : (k - l) p = k p - l p := rfl
  rw [sub]
  simp only [N.pre_apply, restrict_position e (tag w) p hp, sub_self]

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
