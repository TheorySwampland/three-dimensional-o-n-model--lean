module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single increasing envelope pays every smaller half-disk tail.
The last half of the radial interval also controls the point pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter Set MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat

variable {S : Finset Sweep.Site → ℝ} {M K R u : ℝ}

def budget (S : Finset Sweep.Site → ℝ) (R : ℝ) :=
  sSup ((fun x => x * Erase.tail S x) '' Ioc 0 R)

variable (hs : StripEntropy S M) (he : ExteriorDecay S) (hk : 0 ≤ K) (hh : Step.HalfBound S K)

include hs he hk hh

theorem tail_anti : AntitoneOn (Erase.tail S) (Ici 0) := by
  intro x hx y _ hxy
  exact setIntegral_mono_set
    ((Erase.integrable_B hs he hk hh).mono_set (Ioi_subset_Ioi hx))
    (.of_forall (Erase.B_nonneg hs he)) (.of_forall fun _ h => hxy.trans_lt h)

theorem budget_bounded (R : ℝ) :
    BddAbove ((fun x => x * Erase.tail S x) '' Ioc 0 R) := by
  refine ⟨R * Erase.tail S 0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mul_le_mul hx.2 (tail_anti hs he hk hh le_rfl hx.1.le hx.1.le)
    (integral_nonneg (Erase.B_nonneg hs he)) (hx.1.le.trans hx.2)

theorem budget_tail (hR : 0 < R) : R * Erase.tail S R ≤ budget S R :=
  le_csSup (budget_bounded hs he hk hh R) ⟨R,⟨hR,le_rfl⟩,rfl⟩

theorem budget_nonneg (R : ℝ) : 0 ≤ budget S R := by
  by_cases hr : 0 < R
  · exact (mul_nonneg hr.le (integral_nonneg (Erase.B_nonneg hs he))).trans
      (budget_tail hs he hk hh hr)
  simp [budget,Ioc_eq_empty_of_le (le_of_not_gt hr),Real.sSup_empty]

theorem budget_mono : MonotoneOn (budget S) (Ioi 0) := by
  intro x hx y _ hxy
  have hp : 0 < x := hx
  exact csSup_le ⟨_,x,⟨hp,le_rfl⟩,rfl⟩ fun _ hz =>
    le_csSup (budget_bounded hs he hk hh y) (image_mono (Ioc_subset_Ioc_right hxy) hz)

theorem budget_dilate (hR : 0 < R) (hu : 1 ≤ u) :
    budget S (u*R) ≤ u * budget S R := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  unfold budget
  refine csSup_le ⟨_,u*R,⟨mul_pos hp hR,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  have hq := div_pos hx.1 hp
  have hi := div_le_self hx.1.le hu
  have hb := le_csSup (budget_bounded hs he hk hh R)
    ⟨x/u,⟨hq,(div_le_iff₀' hp).mpr hx.2⟩,rfl⟩
  have hm := tail_anti hs he hk hh (show x/u ∈ Ici 0 from hq.le) hx.1.le hi
  refine (mul_le_mul_of_nonneg_left hm hx.1.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hp.le)
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem budget_half (hR : 0 < R) : R^2 * Erase.B S R ≤ 4*budget S R := by
  have hi := (Erase.integrable_B hs he hk hh).mono_set (Ioi_subset_Ioi (half_pos hR).le)
  have hJ : Ioc (R/2) R ⊆ Ioi (R/2) := Ioc_subset_Ioi_self
  have h₁ : (R/2) * Erase.B S R ≤ Erase.tail S (R/2) := by
    refine le_trans ?_ (setIntegral_mono_set hi (.of_forall (Erase.B_nonneg hs he))
      (.of_forall fun _ hx => hJ hx))
    have heq : (∫ _ in Ioc (R/2) R, Erase.B S R) = R/2 * Erase.B S R := by
      rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr (half_le_self hR.le)),
        smul_eq_mul,sub_half]
    rw [← heq]
    apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hi.mono_set hJ)
      measurableSet_Ioc
    intro x hx
    exact TwoSided.pressure_antitone hs.submod hs.site (Step.window_halfDisk x).measurable
      (Step.window_halfDisk R).measurable (inter_subset_inter_left _ (Metric.ball_subset_ball hx.2)) _
  have h₂ : R/2 * Erase.tail S (R/2) ≤ budget S R := le_csSup (budget_bounded hs he hk hh R)
    ⟨R/2,⟨half_pos hR,half_le_self hR.le⟩,rfl⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ hR.le,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
