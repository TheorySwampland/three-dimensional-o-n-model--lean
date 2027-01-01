module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the relative mass increments of the core against the original
partition function, including its weak tail at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

open Source.Expansion (raw)
open Source.Tail.Center (screen)
variable {V : ℝ}

theorem finish (F : Frame) (hf : CompactSource f) (z : Site) (hk : 1 ≤ k) :
    ∃ T ≥ (1:ℝ), F.removed (T*k) z f = f := by
  obtain ⟨D,hd⟩ := hf.compact.isCompact.isBounded.exists_norm_le
  let T := max 1 (D+‖F.position z‖)
  have ht : 1 ≤ T := le_max_left ..
  have hp := zero_lt_one.trans_le ht
  have h₁ := zero_lt_one.trans_le hk
  refine ⟨T,ht,?_⟩
  funext x
  rw [Frame.removed]
  by_cases hx : f x = 0
  · rw [hx,zero_mul]
  have hu := (norm_sub_le x (F.position z)).trans
    ((add_le_add (hd x (subset_closure hx)) le_rfl).trans (le_max_right 1 _))
  rw [Insertion.cut_one (mul_pos hp h₁) (hu.trans (le_mul_of_one_le_right hp.le hk)),mul_one]

theorem ratio (hν : IsFreeBoundaryState betaChi F.ν) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (ht : 0 ≤ F.t) (hf : PositiveSource f B) (hb : 1 ≤ B) (hm : Decay σ A c f)
    (ha : 1 ≤ A) (hc : 1 ≤ C) (hh : Allow F.ν B C) (hz : dist c (F.position z) ≤ 1)
    (hk : 1 ≤ k) (hd : A ≤ k) :
    |F.mass f - F.mass (F.removed k z f)| ≤ Center.total*(C*A*F.mass f*k^(-5/4:ℝ)) := by
  obtain ⟨T,hT,hx⟩ := finish F hf.toCompactSource z hk
  have hp := zero_lt_one.trans_le (Frame.mass_one hν hρ.1 hf.toCompactSource hf.nonneg)
  have hA := zero_lt_one.trans_le ha
  have hC := zero_lt_one.trans_le hc
  have hk' := zero_lt_one.trans_le hk
  have step (u : ℝ) (hku : k ≤ u) (v : ℝ) (hv : v ∈ Icc u (2*u)) :
      |F.mass (F.removed v z f)-F.mass (F.removed u z f)| ≤ C*A*F.mass f*u^(-5/4:ℝ) := by
    have hu := hk.trans hku
    have hu' := zero_lt_one.trans_le hu
    have hg := hf.band F z hu' hv.1
    refine (mass_move hν hρ.1 hf hu' hv.1 (H := C*(A*u^(-5/4:ℝ))) ?_).trans_eq (by ring)
    intro I hi
    refine hh rfl ht hρ (hf.removed F u z) hg.toCompactSource hg.nonneg u hu _
      ⟨by positivity,dilute_one ha (hd.trans hku)⟩ ?_ z
      (fun y hy => (Band.placement hu' hv _ _ _ y hy).2) I hi
    intro y
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hb)
    by_cases hy : F.band u v z f y = 0
    · rw [hy,mul_zero]; positivity
    have he := (Band.placement hu' hv _ _ _ y hy).1
    have hy' := volume hm ha one_pos hu' (y := y) (by
      rw [one_mul,depth,← dist_eq_norm]
      linarith only [dist_triangle y c (F.position z),hz,he])
    rw [strength,one_rpow,mul_one] at hy'
    exact (mul_le_mul_of_nonneg_left (Band.upper hf F z _ _ y) (pow_nonneg hu'.le _)).trans hy'
  have hi : 0 ≤ C*A*F.mass f*k^(-5/4:ℝ) := by positivity
  rw [← congrArg F.mass hx]
  conv_rhs => rw [hx]
  refine Center.accumulate
    (f := fun u => F.mass (F.removed (u*k) z f) - F.mass (F.removed k z f)) hT hi ?_ ?_
  · rw [one_mul,sub_self,abs_zero]
    exact hi
  intro u hu v hv _
  rw [sub_sub_sub_cancel_right]
  have h := step (u*k) (le_mul_of_one_le_left hk'.le hu.1) (v*k)
    ⟨mul_le_mul_of_nonneg_right hv.1 hk'.le,by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hv.2 hk'.le⟩
  rw [mul_rpow (zero_le_one.trans hu.1) hk'.le] at h
  exact h.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu.1
      (by norm_num : (-5/4:ℝ) ≤ -1/8)) hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
