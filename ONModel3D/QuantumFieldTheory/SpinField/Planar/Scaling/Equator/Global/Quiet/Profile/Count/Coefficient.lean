module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The coefficient of the central spin is defined by large free walls.
Its uniqueness makes subtraction of two fluxes and summation over
an annulus exact, even when their initial walls are different. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Filter Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single
open Thermal.Exclusion.Wall.Prediction (pin)
open scoped Topology

structure HasCount (ν : State) (X : Observable) (b : ℝ) : Prop where
  bounded : IsBoundedObservable X
  limit : Tendsto (fun R => prediction (X - b • spin 0) R / leg ν R) atTop (𝓝 0)

open Classical in
def coefficient (ν : State) (X : Observable) : ℝ :=
  if h : ∃ b, HasCount ν X b then h.choose else 0

variable {ν : State} {X Y : Observable} {b c α W : ℝ} {l : ℕ}

theorem HasCount.unique (hb : HasCount ν X b) (hc : HasCount ν X c)
    (hν : IsFreeBoundaryState betaChi ν) : b = c := by
  obtain ⟨α,C,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  have ht := (hc.limit.add hb.limit).const_mul (40*C*H)
  rw [zero_add,mul_zero] at ht
  have h : |b-c| ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with R hr
    rw [← add_div,← mul_div_assoc,le_div_iff₀ (leg_pos hν R)]
    exact separation a hH hp hr hb.bounded b c
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem HasCount.value (h : HasCount ν X b) (hν : IsFreeBoundaryState betaChi ν) :
    coefficient ν X = b := by
  have he : ∃ b, HasCount ν X b := ⟨_,h⟩
  rw [coefficient,dite_eq_left he]
  exact he.choose_spec.unique h hν

theorem HasCount.add (h : HasCount ν X b) (k : HasCount ν Y c)
    (hν : IsFreeBoundaryState betaChi ν) : HasCount ν (X+Y) (b+c) := by
  have hs : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have ht := h.limit.add k.limit
  rw [zero_add] at ht
  refine ⟨h.bounded.add k.bounded,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun R =>
      div_nonneg (prediction_nonneg ..) (leg_pos hν _).le) ?_⟩
  filter_upwards with R
  rw [add_smul,add_sub_add_comm,← add_div]
  exact div_le_div_of_nonneg_right (prediction_add_le (h.bounded.sub (hs.smul b))
    (k.bounded.sub (hs.smul c)) R) (leg_pos hν _).le

theorem HasCount.smul (h : HasCount ν X b) (r : ℝ) : HasCount ν (r • X) (r*b) := by
  refine ⟨h.bounded.smul r,?_⟩
  have ht := h.limit.const_mul |r|
  rw [mul_zero] at ht
  refine ht.congr fun R => ?_
  rw [← smul_smul,← smul_sub,prediction_smul,mul_div_assoc]

theorem HasCount.sub (h : HasCount ν X b) (k : HasCount ν Y c)
    (hν : IsFreeBoundaryState betaChi ν) : HasCount ν (X-Y) (b-c) := by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using h.add (k.smul (-1)) hν

theorem HasCount.central (ν : State) : HasCount ν (spin 0) 1 := by
  refine ⟨coordinate_bounded 0 0,tendsto_const_nhds.congr fun R => ?_⟩
  have h : prediction 0 R = 0 := by
    simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 0 R
  rw [one_smul,sub_self,h,zero_div]

theorem HasCount.zero (ν : State) : HasCount ν 0 0 := by
  simpa only [zero_smul,zero_mul] using (HasCount.central ν).smul 0

theorem HasCount.sum {ι : Type*} (hν : IsFreeBoundaryState betaChi ν)
    (s : Finset ι) {F : ι → Observable} {a : ι → ℝ} (h : ∀ i ∈ s, HasCount ν (F i) (a i)) :
    HasCount ν (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasCount.zero ν
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hν

theorem of_fit {V : Fin 2 → Observable} (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α)
    (h : IsBoundedObservable (V 0)) (hf : ∀ R, l ≤ R → Fit ν α V l R b W) :
    HasCount ν (V 0) b := by
  have hd : Tendsto (fun R : ℕ => (l:ℝ)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (hd.rpow_const (Or.inr hα.le)).const_mul (W / leg ν l)
  rw [Real.zero_rpow hα.ne',mul_zero] at ht
  refine ⟨h,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun R => div_nonneg (prediction_nonneg ..) (leg_pos hν R).le) ?_⟩
  filter_upwards [eventually_ge_atTop l] with R hr
  refine (div_le_div_of_nonneg_right ((hf R hr).2 0) (leg_pos hν R).le).trans_eq ?_
  have hl := leg_pos hν l
  have hR := leg_pos hν R
  unfold price gain
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
