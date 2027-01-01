module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Block

/-! The padding letter outside the designated support transforms
with the alphabet. Thus the base equation can use a single physical
table for all padded words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open Network Network.Flow Finset Function
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Symmetry.Cube (action inside probe pin letter_inside zone_digit)
open Symmetry (move)
open Turn (Same)
open Report (zone)
open Gap.Array (pinned trim row change)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u v γ t : ℝ} {η : Wide} {m : ℕ}
    (β : Group3 →* Equiv.Perm A) (g : Group3)

variable (b : Buffer F m u v t) (h : Room F u η γ) (o : F.Tables)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    {O P : Family} (ho : Symmetry.Cube.Cover F u O) {c : ℝ}
    (he : ∀ x, probe h o O (action g x) = c * probe h o P x)

include hi ho he in
theorem padded_row (k : Packing.Grid m) {X Y : ↥(zone m t) → A → Mass F u}
    (hx : ∀ i a, Same η (X i a) (action g (Y (Symmetry.Cube.inside g m t i) (β g a)))) (a : A) (w : Word A m) :
    Gap.Array.extend (zone m t) ((β g).symm a) (row (b.test k η h.fit.one (probe h o O)) X) w =
      c * Gap.Array.extend (zone m t) a (row (b.test (digit g.1 m k) η h.fit.one (probe h o P)) Y)
        ((Symmetry.pull β g m).symm w) := by
  rw [Gap.Array.extend,Gap.Array.extend]
  by_cases hp : pinned (zone m t) ((β g).symm a) w
  · rw [ite_eq_left hp,ite_eq_left ((pin β g a w).mp hp)]
    let f := fun i => X i (trim (zone m t) w i)
    let z := fun i => Y i (trim (zone m t) ((Symmetry.pull β g m).symm w) i)
    have hz : ∀ i, Same η (f i) (action g (z (Symmetry.Cube.inside g m t i))) := by
      intro i
      dsimp only [z,trim]
      rw [show (Symmetry.Cube.inside g m t i).val = digit g.1 m i.val from rfl,letter_inside]
      exact hx i _
    exact ((block b g k h hz).observed h hi O ho).trans (he _)
  rw [ite_eq_right hp,ite_eq_right (mt (pin β g a w).mpr hp),mul_zero]

variable {U : A → Mass F u} (hf : Symmetry.Spatial.Strong β η U)

include hi ho he hf in
theorem variation (V : Children A (Mass F u) m) (i : Packing.Grid m) (a : A) (w : Word A m) :
    change (zone m t) ((β g).symm a) (b.test i η h.fit.one (probe h o O)) U (Symmetry.move β action g V i) i w =
      c * change (zone m t) a (b.test (digit g.1 m i) η h.fit.one (probe h o P)) U (V (digit g.1 m i))
        (digit g.1 m i) ((Symmetry.pull β g m).symm w) := by
  rw [change,change]
  by_cases hp : i ∈ zone m t
  · rw [dite_eq_left hp,dite_eq_left ((zone_digit g m t i).mp hp)]
    refine padded_row β g b h o hi ho he i ?_ a w
    intro j x
    let l : ↥(zone m t) := ⟨i,hp⟩
    have hl : Symmetry.Cube.inside g m t l = ⟨digit g.1 m i,(zone_digit g m t i).mp hp⟩ := rfl
    rw [← hl]
    by_cases hj : j = l
    · subst j
      change Same η (update (fun _ => U) l (Symmetry.move β action g V i) l x) _
      rw [update_self,update_self]
      exact Same.refl _
    rw [update_of_ne hj,update_of_ne ((Symmetry.Cube.inside g m t).injective.ne hj)]
    exact (hf g x).symm
  rw [dite_eq_right hp,dite_eq_right (mt (zone_digit g m t i).mpr hp),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
