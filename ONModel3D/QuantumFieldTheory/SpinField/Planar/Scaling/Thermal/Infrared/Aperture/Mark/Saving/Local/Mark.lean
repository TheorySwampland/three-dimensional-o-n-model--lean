module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Price
import Mathlib.Tactic.Ring

/-! Restore one or two actual time marks. The single-mark bound
keeps the two-point function of the remaining endpoints. The paired
case uses both local lower bounds and both cross estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local

open NonGaussian Bridge Bridge.Prediction
open NonGaussian.Threshold (axial)
open NonGaussian.Dipole.Label (Far)
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Forward (Space five one double)
open NonGaussian.Qualification (amplitude)
open scoped ENNReal

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" N => Clock.graph τ N

variable {N s K r : ℕ} {x y a c u v : Cell N} {L t S C : ℝ}

structure Ready (x y : Cell N) (L t S : ℝ) (s r K : ℕ) (C : ℝ) : Prop where
  shrink : Shrink τ K
  positive : 0 < s
  gap : ((K*s : ℕ):ℝ) ≤ t/4
  space : Space x y L t S s
  volume : ∀ a ∈ band (N := N) x.val t S, Prediction.region a.val (K*s) ⊆ box N
  prices : Price.Prices τ (box N) r s C

variable {τ}

theorem Ready.place (h : Ready τ x y L t S s r K C) (ha : a ∈ band x.val t S) :
    ∃ b, Placed τ x y a b L s :=
  Local.place h.shrink h.positive (h.volume a ha) h.gap h.space ha

theorem Ready.single (h : Ready τ x y L t S s r K C) (ha : a ∈ band x.val t S)
    (hu : 2*S ≤ dist u.val x.val) (hv : 2*S ≤ dist v.val x.val) :
    forward (G N) (ball x.val L) x y (a,a) (u,v) ≤ ENNReal.ofReal
      (24 * C * amplitude ν (r/4)^3 * (axial ν r / axial ν s) *
        (axial ν r + twoPoint ν (u.val-v.val))) := by
  obtain ⟨b,hb⟩ := h.place ha
  have hc := h.prices.one x y a b u v hb.left hb.right
    (h.space.clear ha hb.offset hu) (h.space.clear ha hb.offset hv)
  refine (one (G N) _ x y hb.off hb.out (h.space.external hu) (h.space.external hv)
    (half_pos ((Length.Return.Active.band τ).axial_pos s)) hb.lower hc).trans_eq ?_
  congr 1
  ring

theorem Ready.paired (h : Ready τ x y L t S s r K C) (ha : a ∈ band x.val t S)
    (hc : c ∈ band x.val t S) (hac : t ≤ dist a.val c.val) :
    forward (G N) (ball x.val L) x y (a,a) (c,c) ≤ ENNReal.ofReal
      (96 * C * amplitude ν (r/4)^4 * (axial ν r / axial ν s)^2) := by
  obtain ⟨b,hb⟩ := h.place ha
  obtain ⟨d,hd⟩ := h.place hc
  have hp := h.prices.two x y a b c d
    (five hb.offset hd.offset hb.left hd.left h.space.small hac)
    (five hb.offset hd.offset hb.right hd.right h.space.small hac)
  have hg : ((K*s : ℕ):ℝ) ≤ dist a.val c.val := by
    linarith only [h.gap,hac,Nat.cast_nonneg (α := ℝ) (K*s)]
  have he : ((K*s : ℕ):ℝ) ≤ dist b.val d.val := by
    rw [hb.offset.parallel hd.offset]
    exact hg
  have he' : ((K*s : ℕ):ℝ) ≤ dist c.val a.val := by rw [dist_comm]; exact hg
  refine (double (G N) _ x y hb.off hb.out hd.off hd.out
    (half_pos ((Length.Return.Active.band τ).axial_pos s)) hb.lower hd.lower
    (cross h.shrink h.positive he') (cross h.shrink h.positive he) hp).trans_eq ?_
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local
end
