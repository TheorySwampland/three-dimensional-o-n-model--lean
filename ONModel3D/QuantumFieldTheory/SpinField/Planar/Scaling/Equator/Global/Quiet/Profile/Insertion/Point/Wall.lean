module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each sufficiently separated wall the smoothed spin costs at
most the physical magnetic power. Replacing it by the central spin
gains the ratio of the displacement to the wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian MeasureTheory Real Set Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Observation.Estimate.Single (spin)

variable {ν : State} {F : Frame} {u r : ℝ} {x : Point 2} {c : ℕ}

private theorem radius_bound (hc : 1 ≤ c) (hr : 0 < r) (hl : 1 ≤ r*exp F.t)
    (hu : 384*(c:ℝ)*r ≤ u) (hx : ‖x‖+F.ρ ≤ r) :
    let l := ⌈2*r*exp F.t⌉₊
    let n := Count.inner (exp F.t) u
    128 ≤ u*exp F.t ∧ F.Covers x (box l) ∧ 1 ≤ l ∧ c*l ≤ n ∧ (l:ℝ)/n ≤ 384*(r/u) := by
  intro l n
  have hp := exp_pos F.t
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hh : 384*r ≤ u := by
    linarith only [hu,mul_le_mul_of_nonneg_right hc' hr.le]
  have hu' : 0 < u := (mul_pos (by norm_num) hr).trans_le hh
  have hm : 128 ≤ u*exp F.t := by
    linarith only [hl,mul_le_mul_of_nonneg_right hh hp.le]
  have h₁ : (l:ℝ) ≤ 3*r*exp F.t := by
    unfold l
    linarith only [hl,Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*r*exp F.t)]
  have h₂ : u*exp F.t ≤ 128*(n:ℝ) := (Count.inner_bounds hm).2.2
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Count.inner_bounds hm).1
  refine ⟨hm,Frame.covers_box ?_,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [add_mul,exp_neg,inv_mul_cancel₀ hp.ne']
    linarith only [hl,mul_le_mul_of_nonneg_right hx hp.le]
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg c),
      mul_le_mul_of_nonneg_right hu hp.le]
  rw [← mul_div_assoc,div_le_div_iff₀ hn hu']
  linarith only [mul_le_mul_of_nonneg_right h₁ hu'.le,mul_le_mul_of_nonneg_right h₂ hr.le]

structure SensorWall (ν : State) (U C : ℝ) : Prop where
  size : 384 ≤ U
  positive : 0 < C
  compare : ∀ {F : Frame}, F.ν = ν → 0 ≤ F.t → 0 < F.ρ →
    ∀ {r u : ℝ}, 0 < r → 1 ≤ r*exp F.t → u ∈ Ioc (0:ℝ) 1 → U*r ≤ u →
    ∀ {x : Point 2}, ‖x‖ + F.ρ ≤ r →
      let n := Count.inner (exp F.t) u
      F.Covers x (box n) ∧
      prediction (F.point x - F.bare) n ≤ C * (r/u) * u^(-(3/4:ℝ)) ∧
      prediction (F.point x) n ≤ C * u^(-(3/4:ℝ))

theorem sensor_wall (hν : IsFreeBoundaryState betaChi ν) :
    ∃ U C : ℝ, SensorWall ν U C := by
  obtain ⟨T⟩ := rate hν
  obtain ⟨B,hB,c,hc,h⟩ := Count.spin_step hν
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  let L := T.K * 64^(3/4:ℝ)
  have hL : 0 < L := mul_pos T.positive (by positivity)
  have hE := T.E.positive
  refine ⟨384*(c:ℝ),B*384*L+T.E.B*L,by linarith only [hc'],by positivity,?_⟩
  intro F hF ht hρ r u hr hl hu hv x hx n
  subst ν
  let l := ⌈2*r*exp F.t⌉₊
  obtain ⟨hm,hd,hl',hn,he⟩ := radius_bound hc hr hl hv hx
  have hln : l ≤ n := (Nat.le_mul_of_pos_left _ hc).trans hn
  have hk : leg F.ν n / amp F.ν F.t ≤ L * u^(-(3/4:ℝ)) := T.inner_leg ht hu hm
  have hu' := hu.1
  have h₀ := (leg_pos hν n).le
  have hq : prediction (F.point x - F.bare) n ≤ B*384*L * (r/u) * u^(-(3/4:ℝ)) := by
    refine (Frame.point_gap hρ hd (fun _ hz => h hl' hz hn 0)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he hB.le) hk
      (div_nonneg h₀ (amp_pos ..).le) (by positivity)).trans_eq (by ring)
  refine ⟨fun z hz => Critical.Cut.box_subset hln (hd z hz),
    hq.trans (by rw [add_mul,add_mul]; exact le_add_of_nonneg_right (by positivity)),?_⟩
  have ha : prediction F.bare n ≤ T.E.B*L*u^(-(3/4:ℝ)) := by
    rw [Frame.bare,prediction_smul,abs_of_pos (inv_pos.mpr (amp_pos ..)),← div_eq_inv_mul]
    refine (div_le_div_of_nonneg_right (T.E.predict _ (hl'.trans hln) 0) (amp_pos ..).le).trans ?_
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hk hE.le
  have h₁ : r/u ≤ 1 := (div_le_one hu').mpr (by
    linarith only [hv,mul_le_mul_of_nonneg_right hc' hr.le,hr])
  have h₂ := prediction_add_le
    ((Rigid.Special.Source.Insertion.point_bounded hρ x).sub F.bare_bounded) F.bare_bounded n
  rw [sub_add_cancel] at h₂
  rw [add_mul]
  exact h₂.trans (add_le_add (hq.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) h₁) (by positivity))) ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
