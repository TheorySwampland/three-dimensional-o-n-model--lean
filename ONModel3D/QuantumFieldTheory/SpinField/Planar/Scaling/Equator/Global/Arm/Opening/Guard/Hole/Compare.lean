module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
import Mathlib.Tactic.FieldSimp

/-! # Two panels on opposite sides of the layer in a finite free graph

The two tables are kept apart, so only walks from one side to the other
are counted. The record stays far from both panels, which bounds the
kernel without any assumption on the shape of the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad abs_le_rad)
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Window.Bridge Window.Bridge.General
open Window.Bridge.Overlap (kernel proximity product edge)
open Window.Ramp (Panel truth)
open Window.Ramp.White (labels)
open Stress.Fixed.Construction.Displacement

variable {Λ J S U V : Finset Site} {o x y : Site} {r n : ℕ} {C ν D M Z H c : ℝ}
    {K L R : Type} [Fintype K] [Fintype L] [Fintype R]
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem ratio_far (hc : 0 < c) (hc' : c ≤ 1) (hJ : Flat J)
    (hx : c * r ≤ |(x 0 : ℝ)|) : ratio r J x ≤ 1/c := by
  have hr' : 0 ≤ (r:ℝ) := Nat.cast_nonneg r
  rw [ratio]
  split
  · exact (one_le_div hc).mpr hc'
  rw [div_le_div_iff₀ (by positivity) hc,one_mul]
  refine le_trans ?_ (le_max_right _ _)
  rw [mul_comm]
  have hm : radius r J x ∈ distances r J x := min'_mem _ _
  rcases mem_insert.mp hm with h|h
  · rw [h]
    exact mul_le_of_le_one_left hr' hc'
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  rw [← he]
  refine hx.trans ?_
  have h₁ := abs_le_rad (x - z) 0
  rwa [Pi.sub_apply,hJ z hz,sub_zero] at h₁

theorem proximity_far (hc : 0 < c) (hc' : c ≤ 1) (hx : c * r ≤ dist x y) :
    proximity r x y ≤ 1/c := by
  refine max_le ((one_le_div hc).mpr hc') ?_
  rw [div_le_div_iff₀ (by positivity) hc,one_mul,mul_comm]
  exact hx.trans (le_max_right _ _)

def far (c ν : ℝ) := ((1/c)^(12*ν/7) * ((1/c)^2)^(8*ν/7)) ^ Overlap.exponent ν

theorem far_nonneg (hc : 0 < c) (ν : ℝ) : 0 ≤ far c ν := by unfold far; positivity

theorem kernel_far (hl : 1/2 ≤ ν) (hu : ν < 3/4) (hc : 0 < c) (hc' : c ≤ 1)
    (hJ : Flat J) (hx : c * r ≤ (x 0 : ℝ)) (hy : (y 0 : ℝ) ≤ -(c * r)) :
    kernel ν r J x y ^ Overlap.exponent ν ≤ far c ν := by
  have hs : 0 ≤ c * r := by positivity
  have hd : c * r ≤ dist x y := by
    rw [← displacement]
    refine le_trans ?_ (abs_le_rad (x - y) 0)
    rw [Pi.sub_apply,Int.cast_sub]
    exact le_trans (by linarith only [hx,hy,hs]) (le_abs_self _)
  have hp := proximity_far hc hc' hd
  have hq : proximity r y x ≤ 1/c := by rwa [Overlap.proximity_symm]
  have h₁ : edge r J x y ≤ 1/c := max_le
    (ratio_far hc hc' hJ (hx.trans (le_abs_self _))) hp
  have h₂ : edge r J y x ≤ 1/c := max_le
    (ratio_far hc hc' hJ ((le_neg_of_le_neg hy).trans (neg_le_abs _))) hq
  have h₃ : product r J x y ≤ (1/c)^2 := by
    rw [sq]
    exact mul_le_mul h₁ h₂ (zero_le_one.trans (Overlap.edge_one ..)) (by positivity)
  have hz := zero_lt_one.trans (Overlap.exponent_gt hl hu)
  refine Real.rpow_le_rpow (Overlap.kernel_nonneg ..) ?_ hz.le
  exact mul_le_mul (Real.rpow_le_rpow (Overlap.proximity_pos ..).le hp (by linarith only [hl]))
    (Real.rpow_le_rpow (zero_le_one.trans (Overlap.product_one ..)) h₃ (by linarith only [hl]))
    (Real.rpow_nonneg (zero_le_one.trans (Overlap.product_one ..)) _) (by positivity)

variable (A : Channel ↥Λ K) (B : Channel ↥Λ L) (Y : Channel ↥Λ R)
local notation "g" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ S

theorem split_total {F : Site → Site → ℝ} (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hB : ∀ i, (B.atSite i).val ∈ U) (hY : ∀ i, (Y.atSite i).val ∈ V)
    (hb : ∀ x, B.price x ≤ Z) (hy : ∀ x, Y.price x ≤ Z) (hz : 0 ≤ Z)
    {P h k : ℝ} (hp : 0 ≤ P) (hf : ∀ x y, 0 ≤ F x y)
    (hc : ∀ i j, (A.join (B.line Y h k)).moment g T
      (B.color i) (Y.color j) (B.atSite i) (Y.atSite j) 2 ≤
        P * F (B.atSite i).val (Y.atSite j).val) :
    A.total B Y g T h k ≤ P * (Z^2 * (∑ x ∈ U, ∑ y ∈ V, F x y)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (charge_two B Y hu hv hB hY hb hy hz (F := F) (fun x _ y _ => hf x y)) hp)
  rw [Channel.total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm P]
  exact mul_le_mul_of_nonneg_left (hc i j) (sq_nonneg _)

theorem split_bound (a : Calibration μ D C ν) (hM : 0 ≤ M)
    (hA : ∀ i, 0 ≤ A.amp i) (hB : ∀ i, 0 ≤ B.amp i) (hY : ∀ i, 0 ≤ Y.amp i)
    (ha : ∀ x, A.price x ≤ M / boxSum μ r)
    (hb : ∀ x, B.price x ≤ M / boxSum μ r)
    (hy : ∀ x, Y.price x ≤ M / boxSum μ r)
    (hl : ∀ i, (B.atSite i).val ∈ U) (hu : ∀ i, (Y.atSite i).val ∈ V)
    (hr : 1 ≤ r) (hv : move o (box (20*r)) ⊆ Λ)
    (hU : U ⊆ move o (box (7*r))) (hV : V ⊆ move o (box (7*r)))
    (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1)) :
    A.info B Y g T ≤ General.factor C ν D M / ((r:ℝ)+1)^6 *
      (∑ x ∈ U, ∑ y ∈ V, raw μ Λ S ν H n r x y) := by
  let G := fun t => D * Window.Prediction.magnetic μ t
  have hz := boxSum_pos a.free r
  have hd := zero_lt_one.trans_le a.one
  have hE : 0 ≤ 3*M*D^2 := by positivity
  have hg (t : ℕ) : boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2 := by
    unfold G
    rw [Window.Prediction.volume a.free]
    exact le_mul_of_one_le_left (boxSum_pos a.free t).le (one_le_pow₀ a.one)
  have hi : move o (box (7*r)) ⊆ Λ := by
    intro x h
    exact hv (in_cube.mpr ((in_cube.mp h).trans (by
      exact_mod_cast (show 7*r ≤ 20*r by omega))))
  let P := Overlap.pairCost C ν (3*M*D^2) * (G r^2)^2
  let F := raw μ Λ S ν H n r
  have hp : 0 ≤ P := mul_nonneg (Overlap.pairCost_pos a.profile.one ..).le (sq_nonneg _)
  have he : A.info B Y g T ≤ P * ((M / boxSum μ r)^2 * (∑ x ∈ U, ∑ y ∈ V, F x y)) / 2 := by
    refine A.info_le B Y g T (fun h h' k k' => ?_)
    have ht (x : ↥Λ) : (A.join (B.line Y h k)).price x ≤
        3*M*D^2 / (((r:ℝ)+1)^3 * G r^2) := by
      unfold G
      rw [Window.Prediction.volume a.free]
      exact (price A B Y ha hb hy h' k' x).trans_eq (by field_simp)
    refine split_total A B Y (hU.trans hi) (hV.trans hi) hl hu hb hy (div_nonneg hM hz.le) hp
      (raw_nonneg a.free hh) fun i j => ?_
    exact General.pair a.free a.profile a.upper hg _ (nonneg A B Y h k hA hB hY)
      hE ht hr hv (B.color i) (Y.color j) _ _ (hU (hl i)) (hV (hu j)) hh hn
  refine he.trans_eq ?_
  unfold P G General.factor
  rw [mul_pow D (Window.Prediction.magnetic μ r),Window.Prediction.magnetic_sq a.free]
  unfold F
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
end
