module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift
import Mathlib.Tactic.FieldSimp

/-! A fixed dyadic displacement compares the box densities in both
directions. Compactness gives a positive limit of the unit ratio on
each tail, with no requirement that the limits agree across tails. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Threshold Filter
open Scaling.Collision (UnitFn)
open Scaling.FirstZero.Return (Tail)
open Harmonic.Magnetic (mesh)
open scoped Topology

variable {ν : History.State} {z : UnitFn} {E : Set ℕ}

private theorem ratio_le {x y u v C B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hy : 0 < y) (hc : 0 < C) (hb : 0 < B)
    (h₁ : u^2 * x ≤ C) (h₂ : C⁻¹ ≤ v^2 * y) (he : y ≤ B * x) :
    u / v ≤ √(B*C^2) := by
  have h : (u/v)^2 ≤ B*C^2 := by
    rw [div_pow, ← mul_div_mul_right _ _ hy.ne']
    have hx : u^2 * y ≤ B * C := calc
      _ ≤ u^2 * (B*x) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = B * (u^2*x) := mul_left_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hb.le
    exact (div_le_div₀ (mul_pos hb hc).le hx (inv_pos.mpr hc) h₂).trans_eq
      (by rw [div_inv_eq_mul, mul_assoc, sq])
  exact (Real.sqrt_sq (div_pos hu hv).le).symm.trans_le (Real.sqrt_le_sqrt h)

private theorem density_shift (hν : IsFreeBoundaryState betaChi ν) (n m : ℕ) :
    boxDensity ν (2^n) ≤ ((2 : ℝ)^m)^3 * boxDensity ν (2^(n+m)) := by
  have h := boxSum_mono hν (show (2 : ℕ)^n ≤ 2^(n+m) from
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right n m))
  rw [boxDensity, boxDensity]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (↑(2^n : ℕ) : ℝ)^3)).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_two, Nat.cast_pow, Nat.cast_two, pow_add (2:ℝ)]
  field_simp

theorem Calibrated.up (hz : Calibrated ν z E) (U : Tail) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (z (mesh n)).val / (z (mesh (n+m))).val)
      (U.val : Filter ℕ) (𝓝 c) := by
  obtain ⟨C,hC,hb⟩ := hz.bound
  have hc := zero_lt_one.trans_le hC
  have ht (j : ℕ) := hb (mesh j)
  simp only [Harmonic.Magnetic.radius] at ht
  have hd (n : ℕ) : 0 < boxDensity ν (2^n) := boxDensity_pos hz.free (by positivity)
  have hp (n : ℕ) : 0 < (z (mesh n)).val := (z (mesh n)).property
  let a := (√(((2 : ℝ)^m)^3 * C^2))⁻¹
  let b := √(slidingConstant * C^2)
  let f (n : ℕ) := (z (mesh n)).val / (z (mesh (n+m))).val
  have hm : Set.Icc a b ∈ U.val.map f := by
    refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun n => ⟨?_, ?_⟩)
    · have hh := ratio_le (hp (n+m)) (hp n) (hd n) hc (by positivity)
        (ht (n+m)).2 (ht n).1 (density_shift hz.free n m)
      simpa only [inv_div] using inv_anti₀ (div_pos (hp (n+m)) (hp n)) hh
    · exact ratio_le (hp n) (hp (n+m)) (hd (n+m)) hc slidingConstant_pos
        (ht n).2 (ht (n+m)).1 (Bridge.Chain.Adaptive.density_far hz.free (by positivity)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
  obtain ⟨c,hmem,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨c, lt_of_lt_of_le (by unfold a; positivity) hmem.1, hl⟩

theorem Calibrated.down (hz : Calibrated ν z E) (U : Tail) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (z (mesh n)).val / (z (mesh (n-m))).val)
      (U.val : Filter ℕ) (𝓝 c) := by
  let V : Tail := ⟨U.val.map (fun n => n-m), Tail.map_le (tendsto_sub_atTop_nat m) U⟩
  have hv : Tendsto (fun n => n-m) (U.val : Filter ℕ) (V.val : Filter ℕ) := tendsto_map
  obtain ⟨c,hc,ht⟩ := hz.up V m
  refine ⟨c⁻¹, inv_pos.mpr hc, ((ht.comp hv).inv₀ hc.ne').congr' ?_⟩
  filter_upwards [(eventually_ge_atTop m).filter_mono U.property] with n hn
  rw [Function.comp_apply, Nat.sub_add_cancel hn, inv_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
