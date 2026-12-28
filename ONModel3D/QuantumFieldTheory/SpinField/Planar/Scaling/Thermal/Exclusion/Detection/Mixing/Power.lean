module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Mirror
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A strictly larger mirror exponent than the source cost gives
a uniform gap between consecutive inspections. The radius threshold
and the ratio are fixed before choosing either source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (box_subset)
open Stress.Fixed (prediction IsBoundedObservable)
open Wall (Observable Pair rim vacuum)
open NonGaussian.Threshold (free_at_chi)

variable {p : Pair} {r s : ℕ} {α d M ε : ℝ}

private theorem cancel {u v x y z C a : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hz : 0 ≤ z)
    (hx : x ≤ 2 * a) (ha : a * z ≤ M * (v/u)^d)
    (h : v^α * y ≤ C * (u^α * x + u^α * a)) :
    y * z ≤ 3 * C * M * (v/u)^(d-α) := by
  have hi := mul_le_mul_of_nonneg_left hx (Real.rpow_pos_of_pos hu α).le
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hv α)
  rw [← mul_assoc]
  calc
    _ ≤ C * (u^α * (2*a) + u^α * a) * z :=
      mul_le_mul_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC.le)) hz
    _ = 3 * C * u^α * (a * z) := by ring
    _ ≤ 3 * C * u^α * (M * (v/u)^d) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by
      rw [Real.rpow_sub (div_pos hv hu),
        show (v/u)^α = v^α/u^α from Real.div_rpow hv.le hu.le α]
      field_simp

theorem residual_of_mirror (ht : Current.BoundedTwist) (hα : 0 ≤ α) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ {s : ℕ} {p : Pair} {d M : ℝ},
      2*r ≤ s → neighborhood p.A ⊆ box r → Mirror p r s α d M →
      Residual p s (C * M * ((s:ℝ)/r)^(d-α)) := by
  obtain ⟨C,hC,h⟩ := Stress.Fixed.Shell.transfers free_at_chi ht hα
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r htr hr s p d M hs ha hm f hf
  obtain ⟨U,hU,hi,hz,hf'⟩ := hm
  obtain ⟨c,hc,hh⟩ := hf' f hf
  refine ⟨c,hc,?_⟩
  have h₁ := (initial hr ha f hf hc).trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  have h₂ := htr s hs _ (IsBoundedObservable.of_continuous (remainder p f c).continuous)
    (remainder_depends ha f hf c) ((r:ℝ)^α * U) (by positivity) hh
  exact cancel (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr (by omega : 0 < s)) hC
    (price_nonneg p s) h₁ hz h₂

theorem mix_of_mirror (ht : Current.BoundedTwist) (hα : 0 ≤ α)
    (hdα : d < α) (_hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ R T : ℕ, 4 ≤ R ∧ 1 ≤ T ∧ ∀ {r s : ℕ} {p : Pair},
      T ≤ r → R*r ≤ s → neighborhood p.A ⊆ box r → box (8*s) ⊆ p.D →
      1 - ε/4 ≤ (source p).real Set.univ → (source p).real Set.univ ≤ 2 →
      Mirror p r s α d M → Bound p ε := by
  obtain ⟨C,hC,h⟩ := bound_of_residual ht
  obtain ⟨D,hD,h'⟩ := residual_of_mirror ht hα
  obtain ⟨T,hT⟩ := eventually_atTop.mp h'
  have hl := (tendsto_rpow_neg_atTop (sub_pos.mpr hdα)).const_mul (C * (D * M))
  simp only [mul_zero,neg_sub] at hl
  obtain ⟨x,hx⟩ := eventually_atTop.mp
    (hl.eventually_le_const (by positivity : 0 < ε/2))
  obtain ⟨R,hR⟩ := exists_nat_gt x
  refine ⟨max 4 R,max 1 T,le_max_left ..,le_max_left ..,?_⟩
  intro r s p hr hs ha hd hm hu hn
  have hr₁ : 1 ≤ r := (le_max_left ..).trans hr
  have hs₁ : 4*r ≤ s := (Nat.mul_le_mul_right r (le_max_left ..)).trans hs
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : x ≤ (s:ℝ)/r := by
    refine hR.le.trans ((le_div_iff₀ hr').mpr ?_)
    exact_mod_cast (Nat.mul_le_mul_right r (le_max_right ..)).trans hs
  have hres := hT r ((le_max_right ..).trans hr) (by omega : 2*r ≤ s) ha hn
  refine h (by omega) (ha.trans (box_subset (by omega))) hd (η := ε/4)
    (by positivity) hm hu hres ?_
  have he := hx _ hratio
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
