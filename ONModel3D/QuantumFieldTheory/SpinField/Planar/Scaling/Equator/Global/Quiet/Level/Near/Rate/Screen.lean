module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a physical width just above the correlation length the screen
can be made arbitrarily cheap. The price estimate is applied only
after both the mollifier norm and the bulk norm are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Critical Critical.Interaction Filter Real Set NonGaussian MeasureTheory
open Interpolate (scale error penalty)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T s p q A D C σ f g : ι → ℝ}
    {a b c Δ κ K v : ℝ} {Q : FieldLaw 2}
    (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (hm : Tendsto m l atTop)

def count : ℕ := 200000

def distance (m : ℝ) := m * Collar.gap (m ^ narrow)
def chargeAt (B m : ℝ) := B / distance m ^ count

theorem distance_eq {m : ℝ} (hm : 0 < m) :
    distance m = (16:ℝ)⁻¹ * m ^ (1+narrow) := by
  rw [distance,Collar.gap,rpow_add hm,rpow_one]
  ring

include hm in
theorem distance_large : Tendsto (fun i => distance (m i)) l atTop := by
  have hp : 0 < 1+narrow := by norm_num [narrow]
  refine (((tendsto_rpow_atTop hp).comp hm).const_mul_atTop
    (by norm_num : (0:ℝ) < (16:ℝ)⁻¹)).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with i hi using (distance_eq hi).symm

include hm in
theorem screen_price (B : ℝ) :
    Order l m (-20) (fun i => chargeAt B (m i)) := by
  have he : ∀ᶠ i in l, ((16:ℝ)⁻¹)^count * m i ^ ((1+narrow)*count) ≤ distance (m i)^count := by
    filter_upwards [hm.eventually_gt_atTop 0] with i hi
    rw [distance_eq hi,mul_pow,rpow_mul_natCast hi.le]
  exact ((const hm B).ratio (by positivity) he).raise (by norm_num [count,narrow])

theorem screen_nonneg {B m : ℝ} (hB : 0 < B) (hm : 0 < m) : 0 ≤ chargeAt B m := by
  rw [chargeAt,distance_eq hm]
  positivity

include hm in
theorem leak (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : Order l m (3-Δ) T)
    (hC : Order l m (-20) C) (κ : ℝ) :
    Order l m (-12) (fun i => Collar.leak hu κ (T i) (m i ^ resolution) (C i)) := by
  have h₁ := hC.mul ((probe_norm hm hΔ).right ‖reading hu (Mean.sample one_pos 0)‖)
  have h₂ := ((hT.left (2+(1-κ)^(-(3-Δ)))).left 2).right
    (√|energy Δ (Sphere.weight (3-Δ))|)
  exact (h₁.mul h₂).raise (by linarith only [hΔ.1])

include hm in
theorem compact_ready (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : Order l m (2-Δ+1/10000) A) (ha : ∀ᶠ i in l, 0 ≤ A i)
    (hc : 0 < c) (ht : ∀ᶠ i in l, c*m i ^ (3-Δ) ≤ T i) :
    ∀ᶠ i in l, Local.Ready hu (T i) (A i) (2*Collar.gap (m i ^ narrow)) (m i ^ reach) := by
  have hd : 0 < 3-Δ := by linarith only [hΔ.2]
  have h₁ := ((radius hm reach).left 4).mul hA
  have h₂ := h₁.below hm
    (show reach+(2-Δ+1/10000) < 3-Δ by unfold reach; linarith only) hc
  have hs : Order l m narrow (fun i => 2*Collar.gap (m i ^ narrow)) := by
    simpa only [Collar.gap,div_eq_mul_inv] using ((radius hm narrow).right (16:ℝ)⁻¹).left 2
  have hs' : ∀ᶠ i in l, 0 ≤ 2*Collar.gap (m i ^ narrow) := by
    filter_upwards [hm.eventually_gt_atTop 0] with i hi
    exact (mul_pos two_pos (Collar.gap_pos (rpow_pos_of_pos hi _))).le
  have h₃ := ((h₁.left 2).mul (hs.rpow hd.le hs')).right ‖reading hu (Local.patch one_pos 0)‖
  have h₄ := ((h₃.pow 2).left 2).small hm (by norm_num [reach,narrow]; linarith only [hΔ.1])
  filter_upwards [ha,h₂,ht,h₄.eventually_le_const zero_lt_one] with i hi hj hk hh
  exact ⟨hi,hj.le.trans hk,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
