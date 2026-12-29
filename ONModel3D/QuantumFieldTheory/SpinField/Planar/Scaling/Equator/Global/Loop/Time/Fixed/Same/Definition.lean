module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Definition
public import UniqueCFT.Entropy.Loop.Turn.Order

/-! At two possibly different positive turns, read the convex joined
profile along the first shoulder and subtract the isolated reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Same

open Quiet.Chord (joined joined_measurableSet)
open UniqueCFT.Entropy.Sweep.Shoulder (left point rise)


def reading (S : Finset Sweep.Site → ℝ) (r X a b y : ℝ) :=
  TwoSided.pressure S (joined r a X b) (-point r a y)

def force (S : Finset Sweep.Site → ℝ) (r X a b : ℝ) :=
  ∫ y in Ioi (0:ℝ), reading S r X a b y - TwoSided.pressure S (left r a) (-point r a y)

def cap (S : Finset Sweep.Site → ℝ) (r X a b d : ℝ) :=
  clip S r d (fun θ => reading S r X a b (rise r θ))

theorem cap_eq (S : Finset Sweep.Site → ℝ) (r X b d : ℝ) :
    cap S r X b b d = outer S r X b d := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {r X a b y : Ω → ℝ}

theorem measurable_reading (S : Finset Sweep.Site → ℝ) (hr : Measurable r) (hX : Measurable X)
    (ha : Measurable a) (hb : Measurable b) (hy : Measurable y) :
    Measurable (fun t => reading S (r t) (X t) (a t) (b t) (y t)) :=
  TwoSided.measurable_pressure S (Quiet.Chord.measurable_joined hr ha hX hb)
    (Shoulder.measurable_point hr ha hy).neg

theorem measurable_force (S : Finset Sweep.Site → ℝ) (hr : Measurable r) (hX : Measurable X)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun t => force S (r t) (X t) (a t) (b t)) := by
  have hm : Measurable (fun t : Ω × ℝ =>
      reading S (r t.1) (X t.1) (a t.1) (b t.1) t.2 -
        TwoSided.pressure S (left (r t.1) (a t.1)) (-point (r t.1) (a t.1) t.2)) :=
    (measurable_reading S (hr.comp measurable_fst) (hX.comp measurable_fst)
      (ha.comp measurable_fst) (hb.comp measurable_fst) measurable_snd).sub
      (TwoSided.measurable_pressure S
        (Shoulder.measurable_left (hr.comp measurable_fst) (ha.comp measurable_fst))
        (Shoulder.measurable_point (hr.comp measurable_fst)
          (ha.comp measurable_fst) measurable_snd).neg)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem radius_mono {r X Y a b : ℝ} (hb : b ∈ Ioo 0 π) (h : X ≤ Y) :
    joined r a X b ⊆ joined r a Y b := by
  rintro z ⟨hz,hz'⟩
  exact ⟨hz, lt_of_lt_of_le hz' (Shoulder.Turn.abscissa_increasing hb h (neg_pos.mpr hz.1))⟩

theorem angle_anti {r X a b u v : ℝ} (ha : 0 < a) (hau : a ≤ u) (hu : u < π)
    (hb : 0 < b) (hbv : b ≤ v) (hv : v < π) :
    joined r u X v ⊆ joined r a X b := by
  rintro z ⟨hz,hz'⟩
  exact ⟨Shoulder.left_antitone r ha hau hu hz,
    lt_of_lt_of_le hz' (Shoulder.abscissa_antitone X hb hbv hv (neg_pos.mpr hz.1))⟩

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
