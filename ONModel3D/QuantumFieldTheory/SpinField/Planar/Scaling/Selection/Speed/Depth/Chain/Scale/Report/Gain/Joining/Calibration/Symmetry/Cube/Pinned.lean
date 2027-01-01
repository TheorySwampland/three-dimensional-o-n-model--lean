module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Change

/-! The padding letter outside the designated support transforms
with the alphabet. Thus the base equation can use a single physical
table for all padded words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Gap.Physical (Block)
open Report (zone)
open Gap.Array (pinned trim row)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u γ t : ℝ} {η : Wide} {m : ℕ}
    (β : Group3 →* Equiv.Perm A) (g : Group3)

theorem letter_inside (w : Word A m) (i : Packing.Grid m) :
    (Symmetry.pull β g m).symm w (digit g.1 m i) = β g (w i) := by
  change β g (w ((digit g.1 m).symm (digit g.1 m i))) = _
  rw [Equiv.symm_apply_apply]

theorem pin (a : A) (w : Word A m) :
    pinned (zone m t) ((β g).symm a) w ↔ pinned (zone m t) a ((Symmetry.pull β g m).symm w) := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := (digit g.1 m).surjective i
    rw [letter_inside,h _ (mt (zone_digit g m t j).mp hi),Equiv.apply_symm_apply]
  intro h i hi
  have he := h _ (mt (zone_digit g m t i).mpr hi)
  rw [letter_inside] at he
  exact (β g).eq_symm_apply.mpr he

variable (b : Block F m u t) (h : Room F u η γ) (o : F.Tables)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    {O P : Family} (ho : Cover F u O) {c : ℝ}
    (he : ∀ x, probe h o O (action g x) = c * probe h o P x)

include hi ho he in
theorem padded_row {X Y : ↥(zone m t) → A → Mass F u}
    (hx : ∀ i a, Same h o (X i a) (action g (Y (inside g m t i) (β g a)))) (a : A) (w : Word A m) :
    Gap.Array.extend (zone m t) ((β g).symm a) (row (b.test η h.fit.one (probe h o O)) X) w =
      c * Gap.Array.extend (zone m t) a (row (b.test η h.fit.one (probe h o P)) Y)
        ((Symmetry.pull β g m).symm w) := by
  rw [Gap.Array.extend,Gap.Array.extend]
  by_cases hp : pinned (zone m t) ((β g).symm a) w
  · rw [ite_eq_left hp,ite_eq_left ((pin β g a w).mp hp)]
    let f := fun i => X i (trim (zone m t) w i)
    let k := fun i => Y i (trim (zone m t) ((Symmetry.pull β g m).symm w) i)
    have hz : ∀ i, Same h o (f i) (action g (k (inside g m t i))) := by
      intro i
      dsimp only [k,trim]
      rw [show (inside g m t i).val = digit g.1 m i.val from rfl,letter_inside]
      exact hx i _
    exact (block b g hi hz O ho).trans (he _)
  rw [ite_eq_right hp,ite_eq_right (mt (pin β g a w).mpr hp),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
