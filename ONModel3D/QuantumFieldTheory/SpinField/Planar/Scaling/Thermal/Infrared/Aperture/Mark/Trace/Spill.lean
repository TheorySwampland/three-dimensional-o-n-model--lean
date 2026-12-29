module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The count at the first mark is dominated by the terminal tube.
A product estimate pays for the first clock without changing the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Long.Cone.Calm (onSet cellMax crossing ballClock measurable_crossing measurable_cellMax
  measurable_ballClock crowd crowd_le measurable_crowd quota)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Current.Twist.Row.Aperture.Chosen (extent extent_pos volume_count volume_measurable volume_bound
  volume_anti product_bound)
open Long.Cone.Calm (quota_spec quota_power count)
variable {γ B C : ℝ} {P : (↥(box N) → ℝ) → Set ↥(box N)}

theorem weighted_tube (h : Funds τ v N m B) {θ : ℝ} (hθ : 0 < θ) (V : Annulus) (i : ℕ)
    (hC : 0 < C) (hy : Delay.whole τ v N (fun s => content v (tube V i v s)) ≤ ENNReal.ofReal (C * θ^2)) :
    mass G (ends v) [sample τ v N] (fun u r =>
      content v (tube V i v r) * Long.Cone.Order.leg G (ends v) u r) 1 ≤
        ENNReal.ofReal ((B + extent V * C) * θ) * capital τ v := by
  let X := fun s : ↥(box N) → ℝ => content v (tube V i v s)
  let Y : Reading ↥(box N) := lag (sample τ v N) 1
  have hm : Measurable X := volume_measurable (tube_seen V i v) v
  have hs : Measurable (repetition τ v N) :=
    (Marks.measurable_lag _ _).mul (Marks.measurable_lag _ _)
  have hv (s : ↥(box N) → ℝ) : X s ≤ ENNReal.ofReal (extent V) :=
    volume_bound (B := tube V i v) (fun _ _ hx => hx.1) s
  have hw : mass G (ends v) [sample τ v N] (fun u r =>
      X r * Long.Cone.Order.leg G (ends v) u r) 1 ≤
      final G (ends v) [] (ends v) (fun s => Y s * X s) 1 := by
    refine (mass_final G zero_le_one (fun _ _ _ ht _ => volume_anti (tube_anti V i v) v ht)).trans ?_
    simpa only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      final_order G (σ := ends v) (τ := ends v) zero_le_one [sample τ v N] hm
  have hz := (ENNReal.ofReal_pos.mpr hθ).ne'
  have hp (s : ↥(box N) → ℝ) :
      Y s * X s ≤ ENNReal.ofReal θ * repetition τ v N s +
        (ENNReal.ofReal (extent V) / ENNReal.ofReal θ) * X s :=
    product_bound hz ENNReal.ofReal_ne_top (hv s)
  refine (hw.trans (final_mono G zero_le_one fun s _ _ => hp s)).trans ?_
  rw [final_add _ (show Measurable fun s => ENNReal.ofReal θ * repetition τ v N s from
      hs.const_mul _),final_scale _ hs,final_scale _ hm]
  refine (add_le_add (mul_le_mul' le_rfl h.second) (mul_le_mul' le_rfl
    ((whole_iff τ v N).mpr hy))).trans_eq ?_
  have hB := h.positive
  have hR := extent_pos V
  rw [← mul_assoc,← mul_assoc,← add_mul,← ENNReal.ofReal_mul hθ.le,
    ← ENNReal.ofReal_div_of_pos hθ,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  field_simp

theorem crowd_bound (hn : 1 ≤ n) (hd : ((2:ℝ)^v)^3 / n ≤ B)
    {r : ↥(box N) → ℝ} (hs : P r ⊆ tube V i v r) :
    crowd P n r ≤ ENNReal.ofReal B * content v (tube V i v r) := by
  unfold crowd
  split
  · rename_i hc
    have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hk : n ≤ count (tube V i v) r := by
      refine hc.le.trans (Finset.card_le_card ?_)
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs (Finset.mem_filter.mp hz).2⟩
    have hb : 0 < B := lt_of_lt_of_le (by positivity) hd
    rw [volume_count,← ENNReal.ofReal_natCast,← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_mul hb.le,← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact ((div_le_iff₀ hN).mp hd).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hb.le)
  · exact zero_le

def limit (v t : ℕ) (γ : ℝ) := quota v (((2:ℝ)^t)^(-(γ/2)))

theorem excess_le (h : Funds τ v N m B) (htv : t ≤ v) (hγ : γ ≤ 1)
    (hC : 0 < C) (hy : Delay.whole τ v N (fun s => content v (tube V i v s)) ≤
      ENNReal.ofReal (C * (((2:ℝ)^t)^(-γ))^2)) (hP : ∀ r, P r ⊆ tube V i v r) :
    ENNReal.ofReal (((2:ℝ)^t)^(γ/4)) * excess τ v (limit v t γ) P ≤
      ENNReal.ofReal ((B + extent V * C) * ((2:ℝ)^t)^(-(γ/4))) * capital τ v := by
  have hT : (0:ℝ) < 2^t := by positivity
  obtain ⟨hn,-,hn'⟩ := quota_spec (quota_power hγ htv)
  rw [← Real.rpow_neg hT.le,neg_neg] at hn'
  have hm : ∀ u, Measurable fun r => content v (tube V i v r) * Long.Cone.Order.leg G (ends v) u r :=
    fun u => (volume_measurable (tube_seen V i v) v).mul (measurable_leg G _ u)
  have hx : excess τ v (limit v t γ) P ≤
      ENNReal.ofReal (((2:ℝ)^t)^(γ/2)) * mass G (ends v) [sample τ v N] (fun u r =>
        content v (tube V i v r) * Long.Cone.Order.leg G (ends v) u r) 1 := by
    rw [← mass_scale G hm]
    refine mass_mono G zero_le_one fun u r _ _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul' (crowd_bound hn hn' (hP r)) le_rfl
  refine (mul_le_mul' le_rfl (hx.trans (mul_le_mul' le_rfl
    (weighted_tube τ h (by positivity) V i hC hy)))).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_left_comm _ (B + extent V * C),← Real.rpow_add hT,← Real.rpow_add hT]
  congr 2
  ring

/-- Each fixed row uses one free volume large enough for all of its layers. -/
def Thin (V : Annulus) (d v N : ℕ) (γ C : ℝ) : Prop :=
  ∀ j t : ℕ, j+t = v → d+1 ≤ t →
    Delay.whole τ v N (fun s => content v (tube V (j+d+1) v s)) ≤
      ENNReal.ofReal (C * (((2:ℝ)^t)^(-γ))^2)

theorem thin (hb : Bounds) (V : Annulus) (d : ℕ) :
    ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < C ∧
      ∀ τ : Length.Band, ∀ v : ℕ, (2:ℝ)^v * Thermal.m τ ≤ 1 →
        ∀ᶠ N in atTop, Thin τ V d v N γ C := by
  obtain ⟨α,K,hα,hα',hK,h⟩ := Guard.volume hb V
  refine ⟨α/2,K*((2:ℝ)^(d+1))^α,by positivity,by linarith,by positivity,fun b u hu => ?_⟩
  filter_upwards [(eventually_all_finset (Finset.Iic u)).mpr
    (fun i hi => h b i u (Finset.mem_Iic.mp hi) hu)] with M hM
  intro j t hj ht
  refine (hM (j+d+1) (Finset.mem_Iic.mpr (by omega))).trans_eq ?_
  have he : (2:ℝ)^t = 2^(d+1) * 2^(u-(j+d+1)) := by rw [← pow_add]; congr 1; omega
  rw [← Real.rpow_mul_natCast (by positivity),show -(α/2)*(↑(2:ℕ):ℝ) = -α by push_cast; ring,
    he,Real.mul_rpow (by positivity) (by positivity),mul_assoc K,
    ← mul_assoc _ (((2:ℝ)^(d+1))^(-α)),← Real.rpow_add (by positivity),add_neg_cancel,
    Real.rpow_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
