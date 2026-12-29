module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local.Dipole

/-! The two root windows use separate copies, so no lower bound
on the distance between their centers is needed. The free endpoints
may coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local

open NonGaussian Bridge Bridge.Prediction
open NonGaussian.Threshold (axial)
open NonGaussian.Dipole.Label (Far)
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Forward (Shift Space triple_far)
open scoped ENNReal

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" N => Clock.graph τ N

variable {N K s : ℕ} {x y a b c d u : Cell N} {L t S : ℝ}

structure Placed (x y a b : Cell N) (L : ℝ) (s : ℕ) : Prop where
  offset : Shift s a b
  off : ¬ ball x.val L a
  out : ¬ ball x.val L b
  left : [x.val,a.val,b.val].Pairwise (Far s)
  right : [y.val,a.val,b.val].Pairwise (Far s)
  lower : ∀ p, Kept (ball x.val L) 1 p → axial ν s / 2 ≤ response (G N) p b a

variable {τ}

theorem place (hK : Shrink τ K) (hs : 0 < s)
    (hvol : Prediction.region a.val (K*s) ⊆ box N)
    (hgap : ((K*s : ℕ):ℝ) ≤ t/4) (h : Space x y L t S s) (ha : a ∈ band x.val t S) :
    ∃ b, Placed τ x y a b L s := by
  have hat := (Finset.mem_filter.mp ha).2.1
  have hl := (dist_nonneg.trans h.close).trans h.inner
  obtain ⟨b,hb,he⟩ := shift hK hs hvol hat (L := L) (by linarith only [hgap,h.inner,hl])
  refine ⟨b,hb,not_lt.mpr (by linarith only [hat,h.inner,hl]),not_lt.mpr ?_,
    triple_far h.small hat hb (by simpa only [dist_self] using hl),
    triple_far h.small hat hb (h.close.trans h.inner),he⟩
  rw [dist_comm]
  linarith only [hat,hb.distance,h.small,h.inner,hl,dist_triangle a.val b.val x.val,
    dist_comm a.val b.val,dist_comm b.val x.val]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local
end
