module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Free

/-! At a rim point of an elevenfold box the entire tenfold box
is still separated from the endpoints. Translate the real clock
comparison to the extended-real normalization of the retained
ordinary bridges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time

open NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical
open Filter
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Thermal
open Scaling.Record.Contact (clock)
open Qualification (amplitude)
open Newton.Contact (Roots)

local notation "ν₀" => XY.freeState betaChi

open Scaling.Record.Contact (TimeBound WeakHit around around_mem disk Rim embed)
open IntegerCharge.Growth.History (State)

variable {N t i l : ℕ} {z : Site} {q : ↥(box N) → ℝ}
  {K A p : ℝ} {ν : State}

theorem room (h : around z t ⊆ box N) : ∀ x ∈ box t, z + x ∈ box N :=
  fun x hx => h (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem pay_eq (h : around z t ⊆ box N) (hq : 0 ≤ q) (a b : ↥(box N)) :
    pay N q z t a b / 2 =
      ∑ j : ↥(around z t), pairResponse (graph N) q a b (embed h j) / 2 := by
  unfold pay Label.diagonal
  rw [Finset.sum_div]
  let f (x : Site) (hx : x ∈ box t) : ↥(around z t) :=
    ⟨z+x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  refine Finset.sum_bij f (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x _ y _ he
    exact add_left_cancel (congrArg Subtype.val he)
  · intro j _
    have hj : j.val-z ∈ box t := mem_box_norm.mpr (around_mem.mp j.property)
    exact ⟨j.val-z,hj,Subtype.ext (add_sub_cancel ..)⟩
  · intro x hx
    have he : place N z x = embed h (f x hx) :=
      Subtype.ext (place_eq (room h) x hx)
    rw [he,four,Sector.residual_pair _ hq]

theorem disk_iff (a : ↥(box N)) :
    disk N z (11*(2:ℝ)^i) a ↔ cube z (11*2^i) a := by
  rw [disk,dist_eq_norm,cube,mem_box_norm,Nat.cast_mul,Nat.cast_pow]
  norm_num

theorem rim_out (a : ↥(box N)) (ha : Rim (graph N) (disk N z (11*(2:ℝ)^i)) a) :
    ¬cube z (10*2^i) a := by
  obtain ⟨_,w,hw,he⟩ := ha
  have hi : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  exact step_out (by omega) (show ¬cube z (11*2^i) w from mt (disk_iff w).mpr hw)
    ((norm_sub_rev _ _).trans (Linear.step_norm he))

theorem weakHit (hK : 0 < K) (hb : Budget N i K) :
    ∀ z, WeakHit ν₀ 11 (2*K) N i z := by
  intro z hs h r hr hr' ht a b ha hb'
  have hc : Linear.Clear r z (11*2^i) :=
    ⟨hr,hr',room hs,fun x hx => ht x ((disk_iff x).mpr hx)⟩
  have hu := hb r z (clear_small hc (by omega)) a b (rim_out a ha) (rim_out b hb')
  have hp : clock ν₀ i * hit N r z (2^i) a b ≤
      2*K * (∑ j : ↥(around z (10*2^i)), pairResponse (graph N) r a b (embed h j) / 2) := by
    rw [← pay_eq h hr,mul_comm (clock ν₀ i)]
    exact hu.trans_eq (by ring)
  have he := ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.ofReal_mul (clock_pos i).le,hit,
    ENNReal.ofReal_toReal (visit_finite _ hr),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K),
    ENNReal.ofReal_sum_of_nonneg
      (fun j _ => div_nonneg (pairResponse_nonneg (graph N) hr a b (embed h j)) zero_le_two)] at he
  exact he

theorem time_bound (hν : IsFreeBoundaryState betaChi ν)
    (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ t, Charge.Regular (boxSum ν) p A t) :
    ∃ D > (0:ℝ), TimeBound ν 11 D := by
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hg ⊢
  let α := min (p-1) (1/16)
  have hα : 0 < α := lt_min (sub_pos.mpr hp) (by norm_num)
  have hα' : α < 1/8 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have ha : 1+α ≤ p := by linarith only [show α ≤ p-1 from min_le_left ..]
  have hu (j : ℕ) : Charge.Regular (X betaChi) (1+α) (max 1 A) (2^j) := by
    intro r hr' hrj
    have hpos : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
    have ht := Real.rpow_le_rpow_of_exponent_ge
      (by positivity : 0 < (r:ℝ) / (↑(2^j:ℕ):ℝ))
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hrj)) ha
    exact (hg _ r hr' hrj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right ..) ht (by positivity) (hA.le.trans (le_max_right ..)))
      (NonGaussian.Threshold.boxSum_pos free_at_chi _).le)
  obtain ⟨L,_,C,hC,hs⟩ := squares hl hK hr hα hα' (le_max_left ..) hu
  obtain ⟨J,hJ,hj⟩ := chain hC hs
  exact ⟨2*J,by positivity,fun i => (hj i).mono fun N h => weakHit hJ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time
end
