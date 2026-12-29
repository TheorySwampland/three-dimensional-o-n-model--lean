module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Clip
import Mathlib.Tactic.Ring

/-! The unused part of the projection decreases with the second radius.
The equal-radius remainder is enough for every outer cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Same

open Quiet.Chord (joined joined_measurableSet)
open UniqueCFT.Entropy.Sweep.Shoulder (left point rise)

open UniqueCFT.Entropy.Sweep.Shoulder (left_measurableSet point_rise rise_nonneg)

variable {S : Finset Sweep.Site → ℝ} {M a b u v r X d : ℝ}

open UniqueCFT.Entropy.Sweep.Shoulder.Corner (leftReading)

theorem above (hs : StripEntropy S M) (r X a b y : ℝ) :
    leftReading S r a y ≤ reading S r X a b y :=
  TwoSided.pressure_antitone hs.submod hs.site (joined_measurableSet _ _ _ _)
    (left_measurableSet _ _) inter_subset_left _

theorem below (hs : StripEntropy S M) (hb : b ∈ Ioo 0 π) (hrX : r ≤ X)
    (a y : ℝ) : reading S r X a b y ≤ reading S r r a b y :=
  TwoSided.pressure_antitone hs.submod hs.site (joined_measurableSet _ _ _ _)
    (joined_measurableSet _ _ _ _) (radius_mono hb hrX) _

theorem reading_integrable (hs : StripEntropy S M) (hi : Shoulder.Fillet.UnitForce S (1/2))
    (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) (1/2)) (hb : b ∈ Ioo 0 π) (hrX : r ≤ X)
    (h : IntegrableOn (reading S r r a b) (Ioi 0)) :
    IntegrableOn (reading S r X a b) (Ioi 0) :=
  h.mono_nonneg (measurable_reading S measurable_const measurable_const
    measurable_const measurable_const measurable_id').aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      ((hi r hr a ha).2.2 y hy).trans (above hs _ _ _ _ _))
    (.of_forall (below hs hb hrX a))

theorem decompose (hs : StripEntropy S M) (hi : Shoulder.Fillet.UnitForce S (1/2))
    (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) (1/2)) (hd : d ∈ Ioc 0 a)
    (hj : IntegrableOn (reading S r X a b) (Ioi 0)) :
    cap S r X a b d - single S r a d + r*force S r X a b =
      r * ∫ y in Ioi (rise r d), reading S r X a b y - leftReading S r a y := by
  have hl : IntegrableOn (leftReading S r a) (Ioi 0) := (hi r hr a ha).1
  have hg := hj.sub hl
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set (show Ioc 0 (rise r d) ⊆ Ioi 0 from Ioc_subset_Ioi_self))
    (hg.mono_set (Ioi_subset_Ioi (rise_nonneg hr.le d)))
  rw [Ioc_union_Ioi_eq_Ioi (rise_nonneg hr.le d)] at hu
  have he := cap_sub hs hr ⟨hd.1,hd.2.trans ha.2⟩ hd.2 X b
  simp only [Pi.sub_apply,leftReading] at hu
  rw [force,hu,mul_add,← he]
  unfold leftReading
  ring

theorem tail_le (hs : StripEntropy S M) (hi : Shoulder.Fillet.UnitForce S (1/2))
    (hr : 0 < r) (ha : a ∈ Ioc (0:ℝ) (1/2)) (hb : b ∈ Ioo 0 π) (hrX : r ≤ X)
    (hd : d ∈ Ioc 0 a) (h : IntegrableOn (reading S r r a b) (Ioi 0)) :
    cap S r X a b d - single S r a d + r*force S r X a b ∈
      Icc 0 (cap S r r a b d - single S r a d + r*force S r r a b) := by
  have hj := reading_integrable hs hi hr ha hb hrX h
  rw [decompose hs hi hr ha hd hj,decompose hs hi hr ha hd h]
  have hl : IntegrableOn (leftReading S r a) (Ioi 0) := (hi r hr a ha).1
  have hu := Ioi_subset_Ioi (rise_nonneg hr.le d)
  exact ⟨mul_nonneg hr.le (integral_nonneg fun _ => sub_nonneg.mpr (above hs _ _ _ _ _)),
    mul_le_mul_of_nonneg_left (integral_mono
      ((hj.sub hl).mono_set hu) ((h.sub hl).mono_set hu)
      (fun y => sub_le_sub (below hs hb hrX a y) le_rfl)) hr.le⟩

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
