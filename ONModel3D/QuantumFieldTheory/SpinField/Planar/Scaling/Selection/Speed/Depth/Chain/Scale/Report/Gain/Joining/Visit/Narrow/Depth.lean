module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common

/-! Choose the depth of the measured record after the interval for the
response has been fixed. Every fixed multiple of the new actual depth
is negligible on the original interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter Meet
open Meet.Weight (actual separation)

variable {l : Filter ℕ} {w J : ℕ → ℝ}

theorem Common.narrow (h : Common l w J) (hw : PositiveScale l w) :
    ∃ J' ≤ J, Common l w J' ∧
      (∀ᶠ s in l, actual w J' s ≤ actual w J s) ∧
      ((fun s => (actual w J' s : ℝ)) =o[l] fun s => (actual w J s : ℝ)) := by
  let J' := fun s => min (J s) (actual w J s : ℝ)
  have hle : J' ≤ J := fun _ => min_le_left ..
  obtain ⟨h₁,h₂,_⟩ := separation hw h.nonneg h.room
  have hc : Common l w J' := by
    refine ⟨h.nonneg.mono fun _ hs => le_min hs (Nat.cast_nonneg _),?_,
      fun P hp => (h.within P hp).mono fun s hs => (hle s).trans hs⟩
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [h.room.bound hε,(h₁.trans h₂).bound hε] with s hs ht
    unfold J'
    rcases le_total (J s) (actual w J s : ℝ) with hh | hh
    · rwa [min_eq_left hh]
    rwa [min_eq_right hh]
  have ho : (fun s => (actual w J' s : ℝ)) =o[l] fun s => (actual w J s : ℝ) := by
    apply (separation hw hc.nonneg hc.room).2.2.trans_isBigO
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hc.nonneg] with s hs
    rw [Real.norm_of_nonneg hs]
    exact min_le_right ..
  refine ⟨J',hle,hc,?_,ho⟩
  filter_upwards [ho.bound one_pos] with s hs
  rwa [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _),Nat.cast_le] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
