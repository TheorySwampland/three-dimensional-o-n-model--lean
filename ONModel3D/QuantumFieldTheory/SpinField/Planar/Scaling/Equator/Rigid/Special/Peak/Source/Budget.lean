module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Stable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two lattice planes for a forward secant at a chosen time
may be rounded independently of the original grid realization. The
error is proportional to the physical separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Stress.Fixed
open Stress.Fixed.Construction.Displacement (stepCost)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Thermal.Exclusion.Detection.Mixing (borel Priced)
open Thermal.Exclusion.Detection.Positive.Cross (stepped previous)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit)
open WallFilter (grad)
open scoped Topology

variable {ι : Type*} {u : Filter ι} {r N q : ι → ℕ} {X : ι → Observable} {R : ι → ℝ}
    {b t δ U : ℝ}

theorem secant_budget (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hr : Tendsto (fun i => (r i : ℝ) / N i) u (𝓝 b)) (hb : 0 < b) (hs : 11 * b < t)
    (hR : Tendsto (fun i => R i / N i) u (𝓝 1))
    (hU : 0 < U) (hx : Priced u r X U) (hq : Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 t)) :
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ (a b : ι → ℕ) (c : ι → ℝ),
      Tendsto (fun i => (a i : ℝ) / N i) u (𝓝 t) ∧
      Tendsto (fun i => (b i : ℝ) / N i) u (𝓝 (t + δ)) ∧
      Tendsto c u (𝓝 δ⁻¹) ∧
      ∀ᶠ i in u, dist (borel (q i) (grad (R i) (X i) 2))
        (c i • (borel (a i) (X i) - borel (b i) (X i))) ≤ C * δ := by
  obtain ⟨D, hD, hd⟩ := cost_inner ht
  let K := stepCost ^ 2 * (D * U)
  have ht' : 0 < t := lt_trans (by positivity) hs
  have hq' := previous hn ht' hq
  have h₁ : Tendsto (fun i => ((11 * r i : ℕ) : ℝ) / N i) u (𝓝 (11 * b)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hr.const_mul 11
  have hbound := (time_order hn h₁ hq' hs).1
  refine ⟨K / b ^ 2 + 1, by unfold K; positivity, ?_⟩
  intro δ hδ
  let m (i : ι) := ⌊δ / 2 * (N i : ℝ)⌋₊
  have hm : Tendsto (fun i => (m i : ℝ) / N i) u (𝓝 (δ / 2)) :=
    radius_limit hn (half_pos hδ)
  have h₂ : Tendsto (fun i => (2 * (m i : ℝ)) / N i) u (𝓝 δ) := by
    simpa only [mul_div_assoc, show 2 * (δ / 2) = δ by ring] using hm.const_mul 2
  refine ⟨fun i => q i - 1, fun i => q i - 1 + 2 * m i,
    fun i => R i / (2 * m i), hq', ?_, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div] using hq'.add h₂
  · have hv := hR.div h₂ hδ.ne'
    rw [one_div] at hv
    refine hv.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact div_div_div_cancel_right₀ (by positivity) _ _
  · have ht₁ := ((hR.mul h₂).div (hr.pow 2) (pow_ne_zero 2 hb.ne')).mul_const K
    have ht₂ : 1 * δ / b ^ 2 * K < (K / b ^ 2 + 1) * δ := by
      rw [show (K / b ^ 2 + 1) * δ = 1 * δ / b ^ 2 * K + δ by ring]
      exact lt_add_of_pos_right _ hδ
    filter_upwards [ht₁.eventually_le_const ht₂, hbound, hx, stepped ht' hq,
      stepped hb (previous hn hb hr), stepped (half_pos hδ) hm,
      hn.eventually_gt_atTop 0, hR.eventually_const_lt one_pos]
      with i hi hj hX hq₀ hr₀ hm₀ hN hR₀
    have hr₂ : 2 ≤ r i := by omega
    have hpos : 0 < R i := by
      by_contra! h
      exact hR₀.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    have hw := (Shell.mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
      (show 0 < r i by omega) hD (hd _ hr₂) hX.1 hX.2.1 (show 8 * r i < 9 * r i by omega)).trans
      (mul_le_mul_of_nonneg_left hX.2.2 hD.le)
    have he := axis_secant (by omega : 0 < r i) hX.1 hX.2.1 hj.le (mul_pos hD hU).le
      hw hpos.le hm₀
    rw [Nat.sub_add_cancel hq₀] at he
    refine he.trans (le_trans (le_of_eq ?_) hi)
    unfold K
    have hri : 0 < (r i : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
