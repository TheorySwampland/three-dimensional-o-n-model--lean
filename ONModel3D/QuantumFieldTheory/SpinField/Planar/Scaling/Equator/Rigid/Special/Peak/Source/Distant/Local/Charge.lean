module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Dose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the Taylor remainder at the local field amplitude. The
background itself can stay large far from the measurement point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

theorem exponential {D : Finset Site} {α : Site → ℝ} {X : Observable}
    (h : Price.Exponential D α X M C) (hd : d ∈ Ioc (0:ℝ) 1) :
    Price.Exponential D α (d • X) (d*M) C := by
  refine ⟨⟨mul_pos hd.1 h.range.1,(mul_le_of_le_one_left h.range.1.le hd.2).trans h.range.2⟩,h.bounded.smul d,?_⟩
  have he : Price.envelope (d*M) (d • X) = Price.envelope M X := by
    funext τ
    simp only [Price.envelope,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hd.1]
    have hp := hd.1
    have hm := h.range.1
    congr 1
    field_simp
  rw [he]
  exact h.bound

namespace Dose

variable (h : Dose F Y.x f g B r d)
include h

theorem price (hy : F.Fits Y u) (hu : 0 < u) (hv : u ≤ v) (hr : 4*v ≤ r)
    (hp : F.Ready P v) {D : Finset Site} (hD : F.region Y.x v ⊆ D) :
    Price.Exponential (D \ Y.core) (F.site (F.blank v Y.x f))
      (F.field (F.band u v Y.x f)) (d*expense (8*v)) P.C := by
  rw [h.field hu hv hr]
  apply exponential _ h.size
  have hh := hp.segment le_rfl le_rfl hp.small
  have hg := hy.band_covers hu hv g
  exact P.field.window rfl hp.smooth ⟨by linarith only [hu,hv],hp.small⟩
    (by linarith only [hh.large]) hh.local_size (h.source.blank F v Y.x)
    (h.trial.band F Y.x hu hv) (hg.mono Finset.sdiff_subset)
    (hg.mono (Finset.sdiff_subset_sdiff hD Y.core_subset))

theorem linear (hy : F.Fits Y u) (hu : 0 < u) (hv : u ≤ v) (hr : 4*v ≤ r)
    (hp : F.Ready P v) :
    Paid (F.region Y.x v) (F.site f)
      (F.mask u Y.x f Y.value - F.mask v Y.x f Y.value -
        F.mask v Y.x f (Y.value * F.field (F.band u v Y.x f)))
      (d*(P.A * Y.charge * (expense (8*v)^2 * P.C))) := by
  have hk := (h.source.band F Y.x hu hv).toCompactSource
  have hd := hy.band_covers hu hv f
  have hb : IsBoundedObservable (F.weight (F.band u v Y.x f)-1-F.field (F.band u v Y.x f)) :=
    ((Frame.covered_weight hp.smooth hk).sub (.of_continuous continuous_const)).sub
      (Frame.covered_field hp.smooth hk)
  rw [Frame.mask_difference hp.smooth h.source,← Frame.mask_sub,← mul_sub]
  have he := (hy.mono hv).paid hp h.source hb (by
    intro τ τ' e
    exact congrArg₂ (· - ·) (congrArg (· - 1) (hd.weight_support hp.smooth hk.integrable e))
      (hd.field_support hp.smooth hk e))
    (fun D hD => (h.price hy hu hv hr hp hD).error)
  refine he.mono ?_
  rw [mul_pow]
  have hm : 0 ≤ P.A*Y.charge*(expense (8*v)^2 * P.C) := by
    have ha := P.wall.pos
    have hc := P.field.positive
    have hj : 0 ≤ Y.charge := prediction_nonneg ..
    positivity
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (show d^2 ≤ d by rw [sq]; exact mul_le_of_le_one_right h.size.1.le h.size.2) hm)

end Dose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
