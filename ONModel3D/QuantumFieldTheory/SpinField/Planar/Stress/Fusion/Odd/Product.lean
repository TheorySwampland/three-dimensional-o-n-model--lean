module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Even

/-!
# Identification of the constant in an even reading

The real part of a weighted charge expansion equals the Cartesian
moment times the real part of its weight. Applying this identity first
to the exterior and then to the interior factors the constant term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open Fusion.Cartesian (coord coord_sum modes group length_group group_map group_perm
  modes_integral mode_product charged spin_limit)
open scoped Topology ComplexConjugate

variable {n m : ℕ} {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
open QFTInfra.CFT

namespace Product

private theorem lattice (hν : IsFreeBoundaryState betaChi ν)
    (l : Fin n → Fin 2) (x : Fin n → Site) (w : ℂ) (t : Bool) :
    (∑ b, (w * coeff l b).re * charged ν (group x b t) (group x b (!t))) =
      w.re * spinMoment (N := 2) ν l x := by
  have he : w * (spinMoment (N := 2) ν l x : ℂ) =
      ∑ b, w * coeff l b * (charged ν (group x b t) (group x b (!t)) : ℂ) := by
    have h (b) : Integrable (fun σ => coeff l b * wave b x σ) ν.toMeasure :=
      ((wave_continuous b x).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
    change w * ((∫ σ, ∏ i, (σ (x i)).val (l i) ∂ν.toMeasure : ℝ) : ℂ) = _
    rw [← integral_complex_ofReal]
    simp_rw [wave_expand]
    rw [integral_finsetSum _ (fun b _ => h b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul,mul_assoc,charged,← modes_integral hν t]
    simp only [wave,mode_product x b t]
  simpa using (congrArg Complex.re he).symm

private theorem scaled (hν : IsFreeBoundaryState betaChi ν)
    (l : Fin n → Fin 2) (x : Fin n → Site) (w : ℂ) (t : Bool) (z : UnitFn) (j : ℕ) :
    (∑ b, (w * coeff l b).re * Cloud.site ν z j (group x b t) (group x b (!t))) =
      w.re * (spinUnit z j ^ n * spinMoment (N := 2) ν l x) := by
  rw [mul_left_comm w.re,← lattice hν l x w t,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Cloud.site,length_group,mul_left_comm]
  rfl

theorem kernel (hc : Channel ν z K Δ c) (l : Fin n → Fin 2)
    {x : Config 2 n} (hi : Function.Injective x) (w : ℂ) (t : Bool) :
    (∑ b, (w * coeff l b).re * reading K c (group x b t) (group x b (!t))) =
      w.re * (c ^ n * K n l x) := by
  have ht := tendsto_finsetSum Finset.univ fun b _ =>
    (hc.site_limit ((group_perm x b t).nodup_iff.mp (List.nodup_ofFn.mpr hi))
      representative_limit).const_mul (w * coeff l b).re
  refine tendsto_nhds_unique ht (((spin_limit hc l hi).const_mul w.re).congr fun j => ?_)
  simpa only [group_map] using! (scaled hc.regular.free l (index j ∘ x) w t z j).symm

theorem independent (hc : Channel ν z K Δ c)
    {x : Config 2 n} (hi : Function.Injective x) (b : Fin n → Bool) (t : Bool) :
    reading K c (group x b t) (group x b (!t)) =
      reading K c (group x b true) (group x b false) := by
  cases t
  · exact hc.swap ((group_perm x b false).nodup_iff.mp (List.nodup_ofFn.mpr hi))
  rfl

theorem factor (hc : Channel ν z K Δ c) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    {x : Config 2 n} {y : Config 2 m} (hi : Function.Injective x)
    (hj : Function.Injective y) (t : (Fin n → Bool) → Bool) :
    (∑ b, ∑ d, (coeff l b * coeff k d).re *
      (reading K c (group x b (t b)) (group x b (!(t b))) *
       reading K c (group y d (t b)) (group y d (!(t b))))) =
      c ^ (m+n) * (K n l x * K m k y) := by
  calc
    _ = (∑ b, (coeff l b).re * reading K c (group x b true) (group x b false)) *
        (c ^ m * K m k y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [independent hc hi b (t b),mul_comm (coeff l b).re,mul_assoc,← kernel hc k hj (coeff l b)
        (t b),Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
    _ = _ := by
      have he := kernel hc l hi 1 true
      simp only [one_mul, Complex.one_re,Bool.not_true] at he
      rw [he,pow_add]
      ring

private theorem charge_limit (hc : Channel ν z K Δ c) (hk : Conformal K Δ) (hΔ : 0 < Δ)
    {A B P N : List (Point 2)} (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hpos : B.length ≤ A.length) (he : Even (A.length+B.length)) :
    Tendsto (fun s : ℝ => s ^ (((A.length:ℝ) + B.length) * Δ) *
      reading K c (shrink s A ++ P) (shrink s B ++ N)) (𝓝[>] 0)
      (𝓝 (reading K c A B * reading K c P N)) := by
  have ht : Tendsto (fun s : ℝ => s^Δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hΔ.ne'] using
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const (p := Δ) (Or.inr hΔ.le)
  have hl := (ht.mul (even_charge_limit hc hk hΔ ha hs hpos he)).add_const
    (reading K c A B * reading K c P N)
  rw [mul_zero,zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  change 0 < s at hs'
  rw [Real.rpow_neg hs'.le,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hs' _).ne',
    sub_add_cancel]

theorem cluster (hc : Channel ν z K Δ c) (hk : Conformal K Δ) (hΔ : 0 < Δ)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) {x : Config 2 n} {y : Config 2 m}
    (he : Even n) (hi : Function.Injective x) (hj : Function.Injective (Fin.cons 0 y)) :
    Tendsto (fun s : ℝ => s ^ ((n:ℝ) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) (𝓝[>] 0)
      (𝓝 (K n l x * K m k y)) := by
  let t (b : Fin n → Bool) : Bool :=
    decide ((group x b false).length ≤ (group x b true).length)
  have hp (b) : (group x b (!(t b))).length ≤ (group x b (t b)).length := by
    by_cases h : (group x b false).length ≤ (group x b true).length
    · simpa only [t,decide_eq_true h,Bool.not_true] using h
    simpa only [t,decide_eq_false h,Bool.not_false] using (not_le.mp h).le
  have hl (b d) := (charge_limit hc hk hΔ
    ((group_perm x b (t b)).nodup_iff.mp (List.nodup_ofFn.mpr hi))
    (Cartesian.group_nodup hj d (t b)) (hp b) (by rw [length_group]; exact he)).const_mul
      (coeff l b * coeff k d).re
  simp only [← Nat.cast_add,length_group] at hl
  have ht := (tendsto_finsetSum Finset.univ fun b _ =>
    tendsto_finsetSum Finset.univ fun d _ => hl b d).div_const (c ^ (m+n))
  have hy := (Fin.cons_injective_iff.mp hj).2
  have cp := hc.pos
  rw [factor hc l k hi hy t,mul_div_cancel_left₀ _ (pow_pos cp _).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [distinct_word hi hj] with s hs
  rw [div_eq_iff (pow_ne_zero _ cp.ne'),mul_assoc,mul_comm _ (c^(m+n)),pair_kernel hc l k hs t]
  simp only [group_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    mul_left_comm _ _ _

end Product

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
