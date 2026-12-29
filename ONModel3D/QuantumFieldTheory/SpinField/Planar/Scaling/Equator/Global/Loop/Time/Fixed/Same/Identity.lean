module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Force
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! Reading the equal-radius profile and bounding the moving pressure
by the same angular cut supplies a uniform integral bound. -/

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

open UniqueCFT.Entropy.Sweep.Shoulder.Fillet (UnitForce)
open UniqueCFT.Entropy.Sweep.Shoulder.Corner (leftReading)

/-- At equal radii the joined pressure and the isolated pressure on
the combined aperture agree after rotation and reflection. -/
structure CircleLaw (S : Finset Sweep.Site → ℝ) (r a b : ℝ) : Prop where
  arc : ∀ θ ∈ Icc 0 a, reading S r r a b (rise r θ) = Radial.Arc.p S r (a+b) (b+θ)
  ray : ∀ x : ℝ, 0 ≤ x → reading S r r a b (rise r a + x*sin a) =
    TwoSided.pressure S (left r (a+b)) (x : ℂ)

theorem identity (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b ≤ 1/2) (he : CircleLaw S r a b) :
    IntegrableOn (reading S r r a b) (Ioi 0) ∧ force S r r a b = Radial.cut S r (a+b) a := by
  have h₁ : a ∈ Ioc (0:ℝ) (1/2) := ⟨ha,(le_add_of_nonneg_right hb.le).trans hab⟩
  obtain ⟨hu,hu'⟩ := arc hs hf hr h₁ hb hab he.arc
  obtain ⟨hv,hv'⟩ := ray hf hi hr h₁ ⟨add_pos ha hb,hab⟩ he.ray
  have hw := hu.union hv
  have hw' := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hu hv
  rw [Ioc_union_Ioi_eq_Ioi (rise_nonneg hr.le a)] at hw hw'
  refine ⟨hw,?_⟩
  obtain ⟨hl,hl',_⟩ := hi r hr a h₁
  rw [force,integral_sub hw hl,hw',hu',hv',hl']
  rfl

theorem charge (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < r) (hX : r ≤ X) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b ≤ 1/4) (he : CircleLaw S r a b) :
    IntegrableOn (reading S r X a b) (Ioi 0) ∧
      (∫ y in Ioi 0, reading S r X a b y) =
        stripCeiling S / 2 * (1-cos a) + force S r X a b ∧
      (∫ y in Ioi 0, |reading S r X a b y|) ≤
        |stripCeiling S| + Radial.equalForce S (log r) (1/4) (1/4) := by
  have hu : a ∈ Ioc (0:ℝ) (1/2) := ⟨ha,by linarith only [hb,hab]⟩
  have hv : b ∈ Ioo (0:ℝ) π := ⟨hb,by linarith only [ha,hab,pi_gt_three]⟩
  obtain ⟨hd,hd'⟩ := identity hs hf hi hr ha hb (by linarith only [hab]) he
  have hj := reading_integrable hs hi hr hu hv hX hd
  obtain ⟨hl,hl',hn⟩ := hi r hr a hu
  refine ⟨hj,?_,?_⟩
  · rw [force,integral_sub hj hl,hl',add_sub_cancel]
  have ho := (Radial.force_ordered hs hf hi (le_refl (1/4:ℝ)) (log r)).mono
    a b _ _ ha.le (by linarith only [hb,hab]) le_rfl hb.le
    (by linarith only [ha,hab]) le_rfl
  rw [Radial.equalForce,exp_log hr,← hd',force,integral_sub hd hl,hl'] at ho
  have hm := integral_mono_ae hj.abs hd
    ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => by
      change |reading S r X a b y| ≤ _
      rw [abs_of_nonneg ((hn y hy).trans (above hs _ _ _ _ _))]
      exact below hs hv hX a y))
  have hc := sub_nonneg.mpr (cos_le_one a)
  have hk := mul_le_mul_of_nonneg_right (le_abs_self (stripCeiling S)) hc
  have hp := mul_le_mul_of_nonneg_left (neg_one_le_cos a) (abs_nonneg (stripCeiling S))
  linarith only [hk,hp,hm,ho]

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
