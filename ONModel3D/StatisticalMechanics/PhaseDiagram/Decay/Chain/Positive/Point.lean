module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Positive

/-! The three-point function with both ordinary labels away from the double label is
`2 α G(u) G(v)` up to a vanishing error, at points with different coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Growth (table triple)
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean of two ordinary labels at sites and one double label at a site. -/
theorem mean_triple (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (x u v : Site) :
    mean i j ν R [.site true u,.site true v,.pole false x] =
      triple i j ν x u v / (double i j ν R * axial i j ν R) := by
  have hv (σ : SpinConfiguration N) : value i j ν R [.site true u,.site true v,.pole false x] σ =
      (((double i j ν R * (Real.sqrt (axial i j ν R) * Real.sqrt (axial i j ν R)))⁻¹ : ℝ) : ℂ) *
        Growth.labels i j {u,v} {x,x} σ := by
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Atom.site,Atom.value,
      signed,ite_true,Bool.false_eq_true,ite_false,Growth.labels,Multiset.insert_eq_cons,
      Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,Multiset.prod_singleton,
      Finsupp.sum_single_index,Complex.ofReal_zero,zero_mul,Complex.ofReal_one,one_mul,mul_one,
      map_pow]
    push_cast
    simp only [mul_inv,div_eq_mul_inv]
    ring
  simp only [mean,hv]
  rw [integral_const_mul,Complex.re_ofReal_mul,triple,Growth.table_flip,table]
  rw [Real.mul_self_sqrt (Growth.axial_pos h hij R).le,div_eq_inv_mul]

theorem mean_triple_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (x u v : Site) :
    0 ≤ mean i j ν R [.site true u,.site true v,.pole false x] := by
  rw [mean_triple h hij]
  exact div_nonneg (Growth.Chain.table_nonneg hij h _ _)
    (mul_nonneg (Growth.double_pos h hij R).le (Growth.axial_pos h hij R).le)

/-- The three-point function is bounded when both ordinary labels are away from the double
label, also if they are close to each other. -/
theorem triple_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ u v : Site,
      a * R ≤ radius u → a * R ≤ radius v →
        mean i j ν R [.site true u,.site true v,.pole false 0] ≤ M := by
  obtain ⟨C₀,R₀,hrec⟩ := hr (5/2) (by norm_num)
  obtain ⟨Λ,hΛ⟩ := exists_nat_ge (4096 / a)
  obtain ⟨K,R₁,hK,-,hcomp⟩ := Growth.record_comparable h hij (by norm_num : (0:ℝ) ≤ 5/2) C₀ Λ
  obtain ⟨C,hC⟩ := (Growth.reflected_estimate h hij).chain (K * K)
  refine ⟨max C 1 * K * K,by positivity,?_⟩
  have hev : ∀ᶠ R : ℕ in atTop, 4096 / a ≤ (R:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev,eventually_ge_atTop R₀,eventually_ge_atTop R₁] with R h1 h2 h3 u v hu hv
  have hR : 4096 ≤ a * R := by rwa [div_le_iff₀' ha] at h1
  have hR0 : (0:ℝ) < R := by
    by_contra hn
    nlinarith
  set r := ⌊a * R⌋₊
  have hr1 : (r:ℝ) ≤ a * R := Nat.floor_le (by positivity)
  have hr2 : a * R < r + 1 := Nat.lt_floor_add_one _
  have hr3 : 4096 ≤ r := Nat.le_floor (by exact_mod_cast hR)
  have hrR : r ≤ R := by exact_mod_cast hr1.trans (mul_le_of_le_one_left hR0.le ha1)
  have hΛ0 : 1 ≤ Λ := by
    have h4 : (0:ℝ) < Λ := (by positivity : (0:ℝ) < 4096 / a).trans_le hΛ
    exact_mod_cast h4
  have hscale (t : ℕ) (ht : r ≤ 128 * t) (ht' : t ≤ r) := hcomp R h3 (hrec R h2) t (by
    have h4 : (R:ℝ) ≤ Λ * t := by
      have h5 : (r:ℝ) ≤ 128 * t := by exact_mod_cast ht
      have h6 : 4096 ≤ a * Λ := by rwa [div_le_iff₀' ha] at hΛ
      have h7 : (4096:ℝ) ≤ r := by exact_mod_cast hr3
      have h8 : a * R ≤ 256 * t := by linarith
      have h9 : 256 * (t:ℝ) ≤ a * Λ * t := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
      refine le_of_mul_le_mul_left ?_ ha
      linarith
    exact_mod_cast h4) ((ht'.trans hrR).trans (Nat.le_mul_of_pos_left _ hΛ0))
  obtain ⟨g1,g2,-,-⟩ := hscale r (by omega) le_rfl
  obtain ⟨g3,-,-,-⟩ := hscale (r/16) (by omega) (Nat.div_le_self _ _)
  obtain ⟨-,-,b1,-⟩ := hscale (r/64) (by omega) (Nat.div_le_self _ _)
  have hg := Growth.axial_pos h hij
  have hb := Growth.double_pos h hij
  have hu' : r ≤ radius (u - 0) := by
    rw [sub_zero]
    exact_mod_cast hr1.trans hu
  have hv' : r ≤ radius (v - 0) := by
    rw [sub_zero]
    exact_mod_cast hr1.trans hv
  have h5 := hC r (by omega) (g3.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left g2 (by positivity))) 0 u v hu' hv'
  have h6 : Real.sqrt (axial i j ν (radius (u - 0)) * axial i j ν (radius (v - 0))) ≤
      K * axial i j ν R := by
    refine (Real.sqrt_le_sqrt (mul_le_mul (Growth.axial_anti h hij hu')
      (Growth.axial_anti h hij hv') (hg _).le (hg _).le)).trans ?_
    rw [Real.sqrt_mul_self (hg _).le]
    exact g1
  rw [mean_triple h hij,div_le_iff₀ (mul_pos (hb R) (hg R))]
  calc triple i j ν 0 u v ≤ C * double i j ν (r / 64) * _ := h5
    _ ≤ max C 1 * (K * double i j ν R) * (K * axial i j ν R) := by
        have := (hb (r/64)).le
        refine mul_le_mul (mul_le_mul (le_max_left C 1) b1 this (by positivity)) h6
          (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hb R).le))
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
