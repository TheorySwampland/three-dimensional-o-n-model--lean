module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the truncation center to any site and sum shell increments from a prescribed starting scale. No common upper bound on the support diameter is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}

def extra (F : Frame) (j : Site) (f : Point 2 → ℝ) (u v : ℝ) :=
  F.weight (F.band u v j f) - (1 : Observable)

theorem finish (h : CompactSource f) (F : Frame) (j : Site) (hk : 1 ≤ k) :
    ∃ T ≥ (1:ℝ), F.removed (T*k) j f = f := by
  obtain ⟨A,ha⟩ := h.compact.isCompact.isBounded.exists_norm_le
  let T := max 1 (A+‖F.position j‖)
  have ht : 1 ≤ T := le_max_left ..
  have hp := zero_lt_one.trans_le ht
  have h₁ := zero_lt_one.trans_le hk
  refine ⟨T,ht,?_⟩
  funext x
  rw [Frame.removed]
  by_cases hx : f x = 0
  · rw [hx,zero_mul]
  have hu : ‖x-F.position j‖ ≤ T := (norm_sub_le ..).trans
    ((add_le_add (ha x (subset_closure hx)) le_rfl).trans (le_max_right ..))
  rw [Insertion.cut_one (mul_pos hp h₁) (hu.trans (le_mul_of_one_le_right hp.le hk)),mul_one]

theorem increment (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hX : IsBoundedObservable X) (j : Site) (u v : ℝ) :
    Source.Expansion.raw F (F.removed v j f) X - Source.Expansion.raw F (F.removed u j f) X =
      Source.Expansion.raw F (F.removed u j f) (X * extra F j f u v) := by
  have he := Frame.read_change (f := f) hρ (hf.toCompactSource.removed F v j)
    (hf.toCompactSource.removed F u j) hX
  have hh : F.removed v j f - F.removed u j f = F.band u v j f := by
    unfold Frame.band Frame.blank
    abel
  have hm := zero_lt_one.trans_le (Frame.mass_one hν hρ hf.toCompactSource hf.nonneg)
  rw [hh] at he
  unfold Frame.read at he
  rw [← sub_div] at he
  exact (div_left_inj₀ hm.ne').mp he

theorem tail (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hj : F.mass f ≤ J) (hX : IsBoundedObservable X)
    (hk : 1 ≤ k) (hc : 0 ≤ C)
    (hp : ∀ u ≥ k, ∀ v ∈ Icc u (2*u), ∃ I : Finset Site,
      Paid I (F.site (F.removed u j f)) (X * extra F j f u v) (C*u^(-5/4:ℝ))) :
    |Source.Expansion.raw F f X - Source.Expansion.raw F (F.removed k j f) X| ≤ Center.total * (C*J*k^(-5/4:ℝ)) := by
  have hm := Frame.mass_one hν hρ hf.toCompactSource hf.nonneg
  have hJ := zero_lt_one.trans_le (hm.trans hj)
  have h₀ := zero_lt_one.trans_le hk
  obtain ⟨T,hT,hf'⟩ := finish hf.toCompactSource F j hk
  have he := Center.accumulate (f := fun t => Source.Expansion.raw F (F.removed (t*k) j f) X -
    Source.Expansion.raw F (F.removed k j f) X) hT (show 0 ≤ C*J*k^(-5/4:ℝ) by positivity)
  rw [hf'] at he
  refine he ?_ ?_
  · rw [one_mul,sub_self,abs_zero]
    positivity
  intro s hs t ht _
  have hs' := zero_lt_one.trans_le hs.1
  obtain ⟨I,hI⟩ := hp (s*k) (le_mul_of_one_le_left h₀.le hs.1) (t*k)
    ⟨mul_le_mul_of_nonneg_right ht.1 h₀.le,by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht.2 h₀.le⟩
  rw [sub_sub_sub_cancel_right,increment hν hρ hf hX]
  have hh := hf.removed F (s*k) j
  have hb := Frame.paid_mean hν hρ hh.toCompactSource hh.nonneg hI
  have hpos := zero_lt_one.trans_le (Frame.mass_one hν hρ hh.toCompactSource hh.nonneg)
  change |Source.Expansion.raw _ _ _ / F.mass _| ≤ _ at hb
  rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at hb
  have hu := (Frame.mass_mono hν hρ hh.toCompactSource hf.toCompactSource hh.nonneg
    (fun y => mul_le_of_le_one_right (hf.nonneg y) (Insertion.cut_mem _ _).2)).trans hj
  refine hb.trans ((mul_le_mul_of_nonneg_left hu hI.nonneg).trans ?_)
  rw [mul_rpow hs'.le h₀.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hs.1 (by norm_num : (-5/4:ℝ) ≤ -1/8)) (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
