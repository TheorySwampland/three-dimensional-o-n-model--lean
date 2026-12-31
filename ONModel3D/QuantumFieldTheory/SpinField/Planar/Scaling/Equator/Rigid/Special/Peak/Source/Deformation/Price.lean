module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge a positive band perturbation separately from the
background. This applies to the first-order part of a mask
change and to the second-order exponential remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource expense)
open Equator.Quiet.Profile.Price (Hole Paid Exponential)
open Stress.Fixed Decay

variable {F : Frame} {B r u v : ℝ} {P : Pricing F.ν B}
    {q : Hole} {f g : Point 2 → ℝ} {a : Mask}

theorem window (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v)
    (hr : F.Ready P v) (hf : PositiveSource f B) (hg : PositiveSource g B)
    {D : Finset Site} (hd : F.region q.x v ⊆ D) :
    Exponential (D \ q.core) (F.site (F.blank v q.x f))
      (F.field (F.band u v q.x g)) (expense (8*v)) P.C := by
  have hh := hr.segment le_rfl le_rfl hr.small
  have he := h.band_covers hu huv g
  exact P.field.window rfl hr.smooth ⟨by linarith only [hu,huv],hr.small⟩
    (by linarith only [hh.large]) hh.local_size (hf.blank F v q.x) (hg.band F q.x hu huv)
    (he.mono Finset.sdiff_subset) (he.mono (Finset.sdiff_subset_sdiff hd q.core_subset))

def first (F : Frame) (u v : ℝ) (q : Hole) (f g : Point 2 → ℝ) :=
  F.mask v q.x f (q.value * F.field (F.band u v q.x g))

theorem linear (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v)
    (hr : F.Ready P v) (hf : PositiveSource f B) (hg : PositiveSource g B) :
    Paid (F.region q.x v) (F.site f) (first F u v q f g)
      (P.A * q.charge * (expense (8*v) * P.C)) := by
  have hk := (hg.band F q.x hu huv).toCompactSource
  exact (h.mono huv).paid hr hf (Frame.covered_field hr.smooth hk)
    ((h.band_covers hu huv g).field_support hr.smooth hk)
    fun _ hD => (window h hu huv hr hf hg hD).linear

theorem error (h : F.Fits q (r/8)) (hr : F.Ready P (8*r))
    (hf : PositiveSource f B) (ha : Shape r a) :
    Paid (F.region q.x (8*r)) (F.site f)
      (masked F a q.x f q.value - F.mask (8*r) q.x f q.value -
        first F (r/8) (8*r) q f (residual F a q.x f))
      (P.A * q.charge * (expense (8*(8*r))^2 * P.C)) := by
  have hu := div_pos ha.pos (by norm_num : (0:ℝ) < 8)
  have huv : r/8 ≤ 8*r := by linarith only [ha.pos]
  let g := residual F a q.x f
  have hg := positive F q.x hf ha
  have hk := (hg.band F q.x hu huv).toCompactSource
  have hd := h.band_covers hu huv g
  have hb : IsBoundedObservable (F.weight (F.band (r/8) (8*r) q.x g)-1-
      F.field (F.band (r/8) (8*r) q.x g)) :=
    ((Frame.covered_weight hr.smooth hk).sub (.of_continuous continuous_const)).sub
      (Frame.covered_field hr.smooth hk)
  rw [difference hr.smooth hf.toCompactSource ha,first,← Frame.mask_sub,← mul_sub]
  refine (h.mono huv).paid hr hf hb ?_ fun _ hD => (window h hu huv hr hf hg hD).error
  intro σ τ e
  exact congrArg₂ (· - ·) (congrArg (· - 1) (hd.weight_support hr.smooth hk.integrable e))
    (hd.field_support hr.smooth hk e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
