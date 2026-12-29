module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two errors at the terminal aperture control the full sequence
of aperture changes because the adjacent signed order uses a shared cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter Set Real MeasureTheory StatisticalMechanics
open scoped Topology
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Probe

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ × ℝ → ℝ} {T : ℝ}

theorem align (hν : IsFreeBoundaryState betaChi ν)
    (hη : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hT : 0 ≤ T)
    (t : ℕ → ℝ) (n : ℕ) {C α q : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hterminal :
      let ρ := distribution hη hn
      ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop,
        |middle (entropy ν) ρ T n t 0 i + caps (entropy ν) ρ T n (t i) w a -
            value (entropy ν) ρ T n (t i) w| ≤ C*w^α ∧
        |value (entropy ν) ρ T n (t i) w - Ratio.mass T n * (2*q)| ≤ C*w^α) :
    Aligned (middle (entropy ν) (distribution hη hn) T n t)
      (fun _ => Ratio.mass T n * (2*q)) := by
  let ρ := distribution hη hn
  let P := middle (entropy ν) ρ T n t
  let L (w a : ℝ) (i : ℕ) := caps (entropy ν) ρ T n (t i) w a
  let V (w : ℝ) (i : ℕ) := value (entropy ν) ρ T n (t i) w
  let v := Ratio.mass T n * (2*q)
  let K := (1 + (2:ℝ)^α)*C
  have hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2 := Chart.label hη hn hs
  have hK : 2*C ≤ K := by
    have hpow : 1 ≤ (2:ℝ)^α := one_le_rpow (by norm_num) hα.le
    have h := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hpow) hC
    simpa only [K,one_add_one_eq_two] using h
  have hK₀ : 0 ≤ K := (mul_nonneg (by norm_num) hC).trans hK
  have hterm : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop,
      |P 0 i + L w a i - V w i| ≤ C*w^α ∧ |V w i - v| ≤ C*w^α := hterminal
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hterm
  have hδpos : 0 < δ := hδ
  refine Quiet.advance (W := fun w a i => P 0 i + L w a i) hK₀ hα
    (dyadic_first hν hη hn hs hT t n) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (lt_min (half_pos hδ) (by norm_num : 0 < (1/64:ℝ)))]
      with w hw a ha
    have hw₁ : w ∈ Ioc 0 δ := ⟨hw.1,by linarith only [(le_min_iff.mp hw.2).1,hδpos]⟩
    have hw₂ : 2*w ∈ Ioc 0 δ := ⟨by linarith only [hw.1],by linarith only [(le_min_iff.mp hw.2).1]⟩
    have hw' : w ∈ Ioc 0 (1/64:ℝ) := ⟨hw.1,(le_min_iff.mp hw.2).2⟩
    have hu₁ : w/2 ∈ Icc (w/4) (w/2) := ⟨by linarith only [hw.1],le_rfl⟩
    have hu₂ : w/2 ∈ Icc ((2*w)/4) ((2*w)/2) := by
      exact ⟨by linarith only,by linarith only [hw.1]⟩
    filter_upwards [hgood hw₁ _ hu₁,hgood hw₂ _ hu₂] with i hi hj
    have horder : L (2*w) a i - L w a i ∈
        Icc (L (2*w) (w/2) i - L w (w/2) i - (V (2*w) i - V w i))
          (V (2*w) i - V w i) :=
      integrate hν hρ hw' ha (step hν hw' ha) T (t i) n
    have hsum : C*(2*w)^α + C*w^α = K*w^α := by
      rw [mul_rpow (by norm_num) hw.1.le]
      unfold K
      ring
    rw [← hsum]
    exact abs_le.mpr ⟨by linarith only [horder.1,(abs_le.mp hi.1).2,(abs_le.mp hj.1).1],
      by linarith only [horder.2,(abs_le.mp hi.2).1,(abs_le.mp hj.2).2]⟩
  · filter_upwards [hterm,Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with w hw hw' a ha
    filter_upwards [hw a ha] with i hi
    refine (abs_sub_le (P 0 i + L w a i) (V w i) v).trans ?_
    calc
      _ ≤ C*w^α + C*w^α := add_le_add hi.1 hi.2
      _ = (2*C)*w^α := by ring
      _ ≤ K*w^α := mul_le_mul_of_nonneg_right hK (rpow_nonneg hw'.1.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
