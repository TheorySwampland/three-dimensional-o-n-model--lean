module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Pinned

/-! A single real variation is acted on exactly. The unchanged
letters need only agree in all exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset Function
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Gap.Physical (Block)
open Report (zone)
open Gap.Array (change row)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u γ t : ℝ} {η : Wide} {m : ℕ}
    (β : Group3 →* Equiv.Perm A) (g : Group3) (b : Block F m u t) (h : Room F u η γ)
    (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    {O P : Family} (ho : Cover F u O) {c : ℝ}
    (he : ∀ x, probe h o O (action g x) = c * probe h o P x)
    {U : A → Mass F u} (hf : Fixed β h o U)

include hi ho he hf

theorem base (a : A) (w : Word A m) :
    Gap.Array.extend (zone m t) ((β g).symm a)
      (row (b.test η h.fit.one (probe h o O)) (fun _ => U)) w =
    c * Gap.Array.extend (zone m t) a (row (b.test η h.fit.one (probe h o P)) (fun _ => U))
      ((Symmetry.pull β g m).symm w) :=
  padded_row β g b h o hi ho he (X := fun _ => U) (Y := fun _ => U) (fun _ a => (hf g a).symm) a w

theorem variation (V : Children A (Mass F u) m) (i : Packing.Grid m) (a : A) (w : Word A m) :
    change (zone m t) ((β g).symm a) (b.test η h.fit.one (probe h o O)) U (move β action g V i) i w =
      c * change (zone m t) a (b.test η h.fit.one (probe h o P)) U (V (digit g.1 m i))
        (digit g.1 m i) ((Symmetry.pull β g m).symm w) := by
  rw [change,change]
  by_cases hp : i ∈ zone m t
  · rw [dite_eq_left hp,dite_eq_left ((zone_digit g m t i).mp hp)]
    refine padded_row β g b h o hi ho he ?_ a w
    intro j x
    let l : ↥(zone m t) := ⟨i,hp⟩
    have hl : inside g m t l = ⟨digit g.1 m i,(zone_digit g m t i).mp hp⟩ := rfl
    rw [← hl]
    by_cases hj : j = l
    · subst j
      change Same h o (update (fun _ => U) l (move β action g V i) l x) _
      rw [update_self,update_self]
      exact Same.refl _
    rw [update_of_ne hj,update_of_ne ((inside g m t).injective.ne hj)]
    exact (hf g x).symm
  rw [dite_eq_right hp,dite_eq_right (mt (zone_digit g m t i).mpr hp),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
