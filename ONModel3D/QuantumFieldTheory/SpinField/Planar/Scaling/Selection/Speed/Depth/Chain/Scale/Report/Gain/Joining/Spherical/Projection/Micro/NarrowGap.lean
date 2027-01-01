module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The spacing rescaling need not equal the geometric shrink. Their ratio contributes once per graph label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Finset Network Network.Flow Network.Volume
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

open Slot (Local ValidLocal)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}

def extra (s : ℝ) (a : Spacing) :=
  8*unitVolume*Real.log s⁻¹ + unitVolume * (Real.log (s/a.val)+3)

theorem extra_nonneg (hs : s ≤ 1) (ha : a.val ≤ s) : 0 ≤ extra s a := by
  have h := a.property.trans_le ha
  have h₁ : 0 ≤ Real.log s⁻¹ := Real.log_nonneg (one_le_inv₀ h |>.mpr hs)
  have h₂ := Real.log_nonneg ((one_le_div a.property).mpr ha)
  have hu := unitVolume_pos
  unfold extra
  positivity

theorem first_bound (w : Local F u) (hF : 1 ≤ F.protect) (hu : u < 1/2)
    (i : Fin w.val.1) : (w.val.2 i).first ≤ 2 := by
  have hb := le_mul_of_one_le_left ((w.val.2 i).last_pos F.ratio_ge).le hF
  refine (Item.first_le F.ratio_ge _).trans ?_
  linarith only [hb,w.property.unit hF hu i,Current.Multiple.radius_nonneg (w.val.2 i).center]

theorem narrow_gap (w : Local F u) (hF : 1 ≤ F.protect) (hu : u < 1/2)
    (hs : s ≤ 1) (ha : a.val ≤ s) :
    gaps (shrink s a w.val).2 2 ≤ gaps w.val.2 2 + (w.val.1:ℝ)*extra s a := by
  by_cases hn : w.val.1 = 0
  · let _ : IsEmpty (Fin w.val.1) := ⟨fun i => (Nat.not_lt_zero i.val) (hn ▸ i.isLt)⟩
    change gaps (narrow s a ∘ w.val.2) 2 ≤ _
    rw [gaps,gaps,omega_empty,omega_empty]
    simp [hn]
  have hs' : 0 < s := a.property.trans_le ha
  let d : Spacing := ⟨s,hs'⟩
  let r := fun i => s * (w.val.2 i).first
  let t := fun i => a.val * (w.val.2 i).first
  let z := fun i => s • (w.val.2 i).center
  have hr (i) : 0 < r i := mul_pos hs' (Item.first_pos _)
  have ht (i) : 0 < t i := mul_pos a.property (Item.first_pos _)
  have hl (i) : t i ≤ r i := mul_le_mul_of_nonneg_right ha (Item.first_pos _).le
  have h₂ (i) : r i ≤ 2 := (mul_le_of_le_one_left (Item.first_pos _).le hs).trans
    (first_bound w hF hu i)
  have he (i) : r i / t i = s / a.val :=
    mul_div_mul_right _ _ (Item.first_pos _).ne'
  have hlo : gaps (shrink s a w.val).2 2 = omega z t 2 := by
    simp only [gaps,shrink,Function.comp_apply,narrow_center,narrow_first,z,t]
  have hhi : gaps (Slot.shrinkBy d w.val).2 2 = omega z r 2 := by
    simp only [gaps,Slot.shrinkBy,Function.comp_apply,Item.center_scale,Item.first_scale,z,r,d]
  have h := cut_change (z := z) hr ht hl h₂ he
  rw [← hlo,← hhi,Fintype.card_fin] at h
  have h₀ := Slot.gaps_shrink_le (a := d) w.property hF hu hs
  have h₁ : 8*unitVolume*Real.log s⁻¹ ≤ (w.val.1:ℝ)*(8*unitVolume*Real.log s⁻¹) := by
    have hu' := unitVolume_pos
    have hpos := Real.log_nonneg ((one_le_inv₀ hs').mpr hs)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  refine h.trans ?_
  unfold extra
  change gaps (Slot.shrinkBy d w.val).2 2 ≤ gaps w.val.2 2 + 8*unitVolume*Real.log s⁻¹ at h₀
  linarith only [h₀,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
