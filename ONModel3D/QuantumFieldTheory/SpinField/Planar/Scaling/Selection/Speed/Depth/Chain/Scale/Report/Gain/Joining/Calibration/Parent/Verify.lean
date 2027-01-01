module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Join

/-! Extend the point formula in the ordinary slots, keeping the
exceptional input fixed throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Finset Function
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Slot (Local Mass point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {m : ℕ} (η : Wide)
    (z : Site) (S : Finset (Grid m)) (i : Grid m) (hi : i ∈ S)

theorem digit_inj : Function.Injective (digit z S i) := by
  intro j k he
  exact (free z S i).equivFin.symm.injective (Subtype.ext
    ((digit_address z S i j).symm.trans ((congrArg (fun a : ↥S => address z a.val) he).trans
      (digit_address z S i k))))

local notation "E" => Mass F u
local notation "I" => {i // i ∈ S}
local notation "J" => Fin (Finset.card (free z S i))

theorem verify {P : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ}
    (a : E) (hp : Gap.Array.Tested Initial.Tested P)
    {L : (J → E) → ℝ} (hl : Gap.Array.Tested Initial.Tested L)
    (h : ∀ y : I → Local F u, P (update (point η ∘ y) ⟨i,hi⟩ a) =
      L (point η ∘ y ∘ digit z S i)) (V : I → E) :
    P (update V ⟨i,hi⟩ a) = L (V ∘ digit z S i) := by
  have hid : Gap.Array.Identifies (Initial.Tested (Ω := Local F u)) (point η) :=
    fun _ _ ha hb => ha.ext_point η hb
  have he : Gap.Array.Insert P a (digit z S i) L := by
    refine Gap.Array.verify hid hp hl (digit_inj z S i) (fun X ho hw => ?_)
    choose w hh using hw
    let y := Function.extend (digit z S i) w (fun _ => Initial.Place.blank F u)
    have hx (k) : X (digit z S i k) = point η (y (digit z S i k)) := by
      rw [hh,show y (digit z S i k) = w k from (digit_inj z S i).extend_apply _ _ k]
    have ha : X = update (point η ∘ y) ⟨i,hi⟩ a := by
      funext j
      by_cases hj : j.val = i
      · rw [show j = ⟨i,hi⟩ from Subtype.ext hj,update_self]
        exact ho _ (by rintro ⟨k,hk⟩; exact digit_ne z S i k (congrArg Subtype.val hk))
      rw [update_of_ne (show j ≠ ⟨i,hi⟩ from fun h => hj (congrArg Subtype.val h))]
      have hn := digit_number z S i _ hj j.property
      have hk := hx (number z S i _ hj j.property)
      rw [hn] at hk
      exact hk
    have hb : X ∘ digit z S i = point η ∘ y ∘ digit z S i := funext hx
    rw [hb,ha,h]
  have hg : update V ⟨i,hi⟩ a ∘ digit z S i = V ∘ digit z S i := by
    funext k
    exact update_of_ne (fun h => digit_ne z S i k (congrArg Subtype.val h)) _ _
  rw [he,hg]
  intro j hj
  have hh : j.val = i := by
    by_contra h
    exact hj ⟨_,digit_number z S i _ h j.property⟩
  rw [show j = ⟨i,hi⟩ from Subtype.ext hh,update_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
