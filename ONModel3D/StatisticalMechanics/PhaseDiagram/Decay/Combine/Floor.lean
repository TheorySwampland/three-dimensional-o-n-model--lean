module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Final
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Floor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Direct
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shell

/-! Quadratic growth of the susceptibility forces the second charge to become small against
the square of the ordinary two-point function on some sequence of scales. If it stays
comparable, the double marks are independent on still intervals, and the comparison of two
scales holds without any statement on the change of the second charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Backward (Within IsPairs IsSecond)
open QuantumFieldTheory.SpinField.Critical (susceptibility)
open Ratio (relative)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b c : ℝ}

/-- The second charge stays comparable with the square of the ordinary two-point function. -/
def Comparable (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ relative i j ν n

theorem relative_pos (h : BoundaryState β ν) (hij : i ≠ j) (n : ℕ) : 0 < relative i j ν n :=
  div_pos (Growth.double_pos h hij _) (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))

theorem relative_le_one (h : BoundaryState β ν) (hij : i ≠ j) (n : ℕ) : relative i j ν n ≤ 1 := by
  have hg := Growth.axial_pos h hij (2 ^ n)
  rw [relative, div_le_one (mul_pos (Real.sqrt_pos.mpr two_pos) hg)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Growth.double_sq h hij, mul_pow, Real.sq_sqrt zero_le_two]
  have h1 := Product.positive hij h (Duration.unit 0) (Duration.unit (axis (2 ^ n)))
    (Duration.unit_nonneg 0)
  rw [Ratio.defect, Duration.two_unit h, sub_zero] at h1
  have h2 := Growth.table_double (i := i) (j := j) h.stationary 0 (axis (2 ^ n))
  rw [sub_zero, ← Duration.windowed_unit] at h2
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h2
  simp only [Multiset.insert_eq_cons, h2] at h1
  change _ ≤ 2 * charge i j 1 ν (axis (2 ^ n)) ^ 2
  linarith

/-- The second arm mass of every outer window has a positive lower bound. -/
theorem second_floor (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Quadratic ν)
    (hc : 0 < c) (hf : ∀ᶠ n : ℕ in atTop, c ≤ relative i j ν n) (ha : 0 < a) (b C : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w, IsShell i j ν a b C (2 ^ n) w →
      ρ ≤ Duration.arm i j ν w 2 := by
  have hfr : Chain.IsFree i j ν := ⟨Frame.newtonian hN h hij hq, Frame.wick hN h hij hq⟩
  have hr := Chain.regular hN h hij hfr
  have hbd := Chain.bounded h hij hr hfr
  have hnull := Chain.null h hij hbd hfr
  have he := Chain.expansion h hij hfr hr hnull (Chain.collar_mean h hij hbd hfr)
  have hpos := Chain.positive h hij hr hbd hnull he
  obtain ⟨θ, hθ, hw⟩ := Leg.second_lower h hij hfr hr hnull he hpos ha b C
  have ht : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((ht.eventually hw).and hf)
  refine ⟨θ * c, by positivity, n₀, fun n hn w hs => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hθ.le) (h1 w hs)
  have hg := Growth.axial_pos h hij (2 ^ n)
  have h3 : double i j ν (2 ^ n) / axial i j ν (2 ^ n) = √2 * relative i j ν n := by
    rw [relative]
    field_simp
  rw [h3]
  exact h2.trans (le_mul_of_one_le_left (relative_pos h hij n).le (Real.one_le_sqrt.mpr one_le_two))

/-- The comparison of two scales on still intervals. -/
theorem onward_of_comparable (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) (hf : Comparable i j ν) (ha : 0 < a) (hab : a < b) :
    ∃ C₀, ∀ C, C₀ ≤ C → Onward i j ν a b C := by
  have hN' : 2 ≤ N.val := by omega
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨C₀, hC₀⟩ := Backward.inward_of_within hN h hij hq ha hab
  refine ⟨C₀, fun C hC => ?_⟩
  have hrel (m : ℕ) := relative_pos (i := i) (j := j) h hij m
  have second {a' : ℝ} (ha' : 0 < a') (b' C' : ℝ) :
      ∃ θ : ℝ, 0 < θ ∧ Within i j ν (1 + 1 / c) (IsSecond i j ν a' b' C' θ) := by
    obtain ⟨ρ, hρ, n₀, hw⟩ := second_floor hN' h hij hq hc hf ha' b' C'
    refine ⟨ρ, hρ, 1, one_pos, 0, n₀, fun m hm n hn _ _ w hs => ?_⟩
    exact (mul_le_of_le_one_right hρ.le (relative_le_one h hij m)).trans (hw n (by omega) w hs)
  obtain ⟨ρ, hρ, n₀, hw⟩ := second_floor hN' h hij hq hc hf (half_pos ha) (2 * b) (2 * C)
  have pairs (d : ℝ) (hd : 0 < d) : Within i j ν (1 + 1 / c) (IsPairs i j ν a b C d) := by
    obtain ⟨κ, hκ, M, m₀, hp⟩ := Backward.pairs_of_lower hN' h hij hq ha hab hρ hw hd
    exact ⟨κ, hκ, M, m₀, fun m hm n hn hs _ => hp m hm n hn hs⟩
  have hr := Chain.regular hN' h hij ⟨Frame.newtonian hN' h hij hq, Frame.wick hN' h hij hq⟩
  obtain ⟨σ, h1, h2, K₁, hsix⟩ := Leg.six_within h hij hr ha b C
  obtain ⟨K, hK, κ, hκ, M, m₀, hcmp⟩ := hC₀ C hC (1 + 1 / c) pairs (second (half_pos ha) _ _)
    (second ha _ _) ⟨σ, h1, h2, K₁, hsix _⟩
  obtain ⟨m₁, hf⟩ := eventually_atTop.mp hf
  refine ⟨κ, hκ, M, max m₀ m₁, K, hK, fun m hm n hn hs =>
    hcmp m ((le_max_left _ _).trans hm) n hn hs ?_⟩
  have h3 := hf m ((le_max_right _ _).trans hm)
  have h4 : relative i j ν n / relative i j ν m ≤ 1 / c :=
    div_le_div₀ zero_le_one (relative_le_one h hij n) hc h3
  have h5 : 0 ≤ relative i j ν n / relative i j ν m := (div_pos (hrel n) (hrel m)).le
  have h6 : 0 < 1 / c := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Under quadratic growth the second charge is not comparable with the square of the ordinary
two-point function. -/
theorem not_comparable (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hq : Quadratic ν) :
    ¬ Comparable i j ν := fun hf => by
  obtain ⟨μ, e, hμ, -, hs, -⟩ := Triangle.costs h hij
  obtain ⟨C₀, hC₀⟩ := onward_of_comparable (a := 1) (b := 2) hN h hij hq hf one_pos one_lt_two
  exact not_quadratic_direct (by omega) h hij hq ⟨Triangle.interval h hij, ⟨μ, hμ.summable, hs⟩,
    Contact.touch_bound h hN hij, 1, 2, C₀, one_pos, one_lt_two, hC₀⟩

/-- The two-point function is `o(1/R)` on every axis if quadratic growth implies the
comparability of the second charge. -/
theorem axial_decay_of_comparable (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hf : Quadratic ν → Comparable i j ν) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R : ℝ) * spinTwoPoint ν (Pi.single k (R : ℤ))) atTop (𝓝 0) := by
  refine axial_decay_direct (by omega) h hij (fun hq => ?_) k
  exact absurd (hf hq) (not_comparable hN h hij hq)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
end
