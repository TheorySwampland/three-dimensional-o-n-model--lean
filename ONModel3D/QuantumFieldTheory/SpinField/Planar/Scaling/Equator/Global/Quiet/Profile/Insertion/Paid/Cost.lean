module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the masked scalar and an exterior window on every finite
graph containing their common region. The full positive background
is restored after projecting across the guard. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid Hole)

variable {F : Frame} {B u v M : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ}
    {D : Finset Site} {X : Observable} {q : Hole}

theorem Fits.inside (h : F.Fits q u) (hρ : 0 < F.ρ) : q.guard ⊆ F.region q.x u := by
  intro z hz
  refine (F.moved_iff q.x z _).mpr (le_trans ?_ (Nat.le_ceil _))
  apply mul_le_mul_of_nonneg_right _ (exp_pos F.t).le
  linarith only [h.close hz,hρ,exp_pos (-F.t),dist_nonneg (x := F.position z) (y := F.position q.x)]

theorem Fits.paid (h : F.Fits q u) (hr : F.Ready P u) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hs : DependsOn X (↑(F.region q.x u \ q.guard) : Set Site))
    (hm : ∀ D, F.region q.x u ⊆ D →
      Price.mean (D \ q.core) (F.site (F.blank u q.x f)) (fun σ => |X σ|) ≤ M) :
    Paid (F.region q.x u) (F.site f) (F.mask u q.x f (q.value * X)) (P.A * q.charge * M) :=
  mask_restore hr.smooth hf (covers_removed hr.smooth hr.large (hr.radius.trans hr.room) _ _)
    (P.wall.paid q (h.inside hr.smooth) (site_nonneg hr.smooth (hf.blank F u q.x).nonneg)
      (h.blank_zero hr.smooth hr.positive) hx hs hm)

theorem Fits.paid_terminal (h : F.Fits q u) (hr : F.Ready P u) (hf : PositiveSource f B) :
    Paid (F.region q.x u) (F.site f) (F.mask u q.x f q.value) (P.A * q.charge) :=
  mask_restore hr.smooth hf (covers_removed hr.smooth hr.large (hr.radius.trans hr.room) _ _)
    (P.wall.alone q (h.inside hr.smooth) (site_nonneg hr.smooth (hf.blank F u q.x).nonneg)
      (h.blank_zero hr.smooth hr.positive))

theorem Fits.paid_window (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v)
    (hr : F.Ready P v) (hf : PositiveSource f B) (hd : F.region q.x v ⊆ D) :
    Price.Exponential (D \ q.core) (F.site (F.blank v q.x f))
      (F.field (F.band u v q.x f)) (expense (8*v)) P.C := by
  have hh := hr.segment le_rfl le_rfl hr.small
  have hg := h.band_covers hu huv f
  exact P.field.window rfl hr.smooth ⟨by linarith only [hu,huv],hr.small⟩
    (by linarith only [hh.large]) hh.local_size (hf.blank F v q.x) (hf.band F q.x hu huv)
    (hg.mono Finset.sdiff_subset) (hg.mono (Finset.sdiff_subset_sdiff hd q.core_subset))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
