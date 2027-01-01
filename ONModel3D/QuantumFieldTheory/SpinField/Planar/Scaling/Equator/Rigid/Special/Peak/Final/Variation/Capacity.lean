module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Analytic prices for the three tests in the marked and unmarked residuals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Price (Hole)
open Source.Expansion (single_test direct_test avoids)

def fieldCost (R C : ℝ) := volumeFee R 1 * (C+C)

def sensorCost (F : Frame) {B : ℝ} (P : Pricing F.ν B) (R C : ℝ) :=
  (F.ρ^3)⁻¹ * volumeFee R 1 * (P.L + (C+C))

theorem Graph.reader (h : Graph F.ν B C) (hr : F.Ready P r)
    (hR : 1 ≤ R) (hs : Segment F f g B M) :
    Reader R (2*fieldCost R C*M) (test F f g 1) := by
  have hm := hs.nonneg
  have hc := zero_le_one.trans h.cost
  have hp := zero_le_one.trans hR
  refine raw_reader hs (.of_continuous continuous_const) (by unfold fieldCost volumeFee; positivity)
    (fun {H u} hu => ?_)
  obtain ⟨T,hT⟩ := F.covers_compact hu.compact.compact
  have hd := h.direct hr hR hu hT
  refine ((direct_test hs P.wall hd).series hs.smooth hs.base hs.direction hd.bounded).mono
    (le_of_eq (by unfold fieldCost volumeFee; ring)) |>.congr fun t _ => ?_
  rw [test,one_mul]

theorem Graph.point (h : Graph F.ν B C) (hr : F.Ready P r)
    (hR : 1 ≤ R) (hs : Segment F f g B M) :
    Reader R (2*sensorCost F P R C*M) (test F f g (F.point 0)) := by
  have hm := hs.nonneg
  have hc := zero_le_one.trans h.cost
  have hp := zero_le_one.trans hR
  have ht := hr.smooth
  have hl := P.sensor.positive
  refine raw_reader hs (Source.Insertion.point_bounded ht _)
    (by unfold sensorCost volumeFee; positivity) (fun {H u} hu => ?_)
  obtain ⟨T,hT⟩ := F.covers_compact hu.compact.compact
  have hd := h.sensor hr hR hu hT
  exact ((direct_test hs P.wall hd).series ht hs.base hs.direction hd.bounded).mono
    (le_of_eq (by unfold sensorCost volumeFee; ring))

theorem Graph.guarded (h : Graph F.ν B C) (hr : F.Ready P r)
    (hR : 1 ≤ R) (hs : Segment F f g B M) {q : Hole} (hq : F.Fits q r) :
    Reader R (2*(P.A*q.charge)*fieldCost R C*M) (blankTest F f g r q) := by
  have hm := hs.nonneg
  have hc := zero_le_one.trans h.cost
  have hp := zero_le_one.trans hR
  have hl := P.wall.pos
  have hq' := q.charge_nonneg
  refine blank_reader hs (by unfold fieldCost volumeFee; positivity) (fun {H u} hu => ?_)
  obtain ⟨T,hT,h₀⟩ := blank_cover hq hr.positive hu.compact
  have hd := h.direct hr hR (hu.blank _ _ _) hT
  have hb := hs.blank r q.x
  have hj := single_test hb P.wall hd (avoids hq hr.positive _ _) h₀
  exact (hj.series hb.smooth hb.base hb.direction
    ((q.bounded.translate q.x).mul hd.bounded)).mono (le_of_eq (by unfold fieldCost volumeFee; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
