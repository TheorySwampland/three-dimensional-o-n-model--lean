module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interpolation on a segment of length m^(1/100) wins over
both the odd and the even response costs. The entropy and the
two flux errors then share a single vanishing majorant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Filter Real Set
open Interpolate (scale error penalty)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T s p q A D C σ : ι → ℝ} {Δ a : ℝ}
    (hm : Tendsto m l atTop)

include hm

theorem Order.interpolation (hσ : Order l m 3 σ) :
    Order l m (-(3/4)) (fun i => error (Flux.unit*σ i) (m i ^ probe) (m i ^ moment)) := by
  have hr := (radius hm probe).div_radius moment
  refine (((hr.pow 8).left (Nat.factorial 8)).mul ((hσ.left Flux.unit).right 3)).raise ?_
  norm_num [probe,moment]

theorem Order.penalty (hA : Order l m (2-Δ+1/10000) A) (hC : Order l m (Δ-2+4/10000) C)
    (hσ : Order l m 3 σ) :
    Order l m (-(1/1000)) (fun i =>
      Interpolate.penalty (m i ^ probe*A i*C i) (Flux.unit*σ i) (m i ^ probe) (m i ^ moment)) := by
  have hb := (((radius hm probe).mul hA).mul hC).raise
    (show probe+(2-Δ+1/10000)+(Δ-2+4/10000) ≤ 11/1000 by unfold probe; linarith only)
  have he := Order.interpolation hm hσ
  have hf := ((hb.right 6).add (he.raise (by norm_num))).left scale
  exact ((hb.mul ((const hm 6).div_radius moment)).raise (by norm_num [moment])).add
    ((he.raise (by norm_num)).add (((hf.left 6).div_square probe).raise (by norm_num [probe])))

theorem Order.loss (hA : Order l m (2-Δ+1/10000) A) (hD : Order l m (1-Δ+2/10000) D)
    (hC : Order l m (Δ-2+4/10000) C) (hσ : Order l m 3 σ) :
    Order l m (-(1/1000)) (fun i =>
      Flux.loss (m i ^ probe) (m i ^ moment) (A i) (D i) (C i) (σ i)) := by
  have hp := Order.penalty hm hA hC hσ
  have hd := (((radius hm probe).mul hD).mul hC).raise
    (show probe+(1-Δ+2/10000)+(Δ-2+4/10000) ≤ -(3/4) by unfold probe; linarith only)
  have he := ((hd.right 6).add (Order.interpolation hm hσ)).left scale
  exact (hp.left 2).add ((he.div_radius probe).raise (by norm_num [probe]))

theorem Order.expenses (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : Order l m (3-Δ) T)
    (hs : Order l m narrow s) (h : ∀ᶠ i in l, 0 ≤ s i)
    (hp : Order l m Δ p) (hq : Order l m Δ q) :
    Order l m (-(1/1000)) (fun i => Rim.error Δ (T i) (s i) (p i) (q i)
      (m i ^ probe) (m i ^ moment) (m i ^ tolerance)) := by
  have ha := hT.odd hs
  have hd := hT.even hs
  have hs' := hs.left 4
  have h' := h.mono fun _ hi => mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hi
  have hb := Order.budget hm hΔ ha hs' h' hp
  have hc := Order.halo hm hΔ hs' h' hq
  have hσ := Order.trace hm hΔ hT hp
  exact ((Order.tilt hm hb).left 2).add ((Order.loss hm ha hd hc hσ).left (2*π))

theorem ready (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : Order l m (3-Δ) T)
    (hs : Order l m narrow s) (h : ∀ᶠ i in l, 0 < s i)
    (hl : ∀ᶠ i in l, a * m i ^ (3-Δ) ≤ T i) (ha : 0 < a) :
    ∀ᶠ i in l, Flux.Ready Δ (T i) (4*s i) (Rim.odd Δ (T i) (s i)) (Rim.even Δ (T i) (s i))
      (m i ^ probe) (m i ^ moment) (m i ^ tolerance) := by
  have hd : 0 < 3-Δ := by linarith only [hΔ.2]
  have hh := h.mono fun _ hi => mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hi.le
  have hy : ∀ᶠ i in l, 0 < T i := by
    filter_upwards [hl,hm.eventually_gt_atTop 0] with i hi hmi
    exact lt_of_lt_of_le (by positivity) hi
  have h₁ : ∀ᶠ i in l, 0 < Rim.odd Δ (T i) (s i) := by
    filter_upwards [hy,h] with i hi hi'
    unfold Rim.odd
    have := Rim.slope_pos hd
    positivity
  have h₂ : ∀ᶠ i in l, 0 < Rim.even Δ (T i) (s i) := by
    filter_upwards [hy,h] with i hi hi'
    unfold Rim.even
    have := Rim.curve_pos hd
    positivity
  have h₃ := Order.affordable hm hΔ
    ((hT.odd hs).raise (by linarith only)) (hs.left 4) hh h₁ hl ha
  have h₄ := Order.affordable hm hΔ
    ((hT.even hs).raise (by linarith only)) (hs.left 4) hh h₂ hl ha
  filter_upwards [hm.eventually_ge_atTop 1,h₃,h₄] with i hi hi₁ hi₂
  exact ⟨one_le_rpow hi (by norm_num [probe]),
    rpow_le_rpow_of_exponent_le hi (by norm_num [probe,moment]),
    rpow_pos_of_pos (zero_lt_one.trans_le hi) _,
    rpow_le_one_of_one_le_of_nonpos hi (by norm_num [tolerance]),hi₁.1,hi₂.1,hi₁.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
