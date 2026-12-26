module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.High

/-! The low-frequency correction: the fluctuation of a dyadic block relative to
the spatial mean and the fluctuation of that mean. The largest block is the full torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

open MeasureTheory PhaseDiagram Moderate.Record
open Moderate.Domination (block block_full)

variable {N : ℕ+} {k i : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {A : Set (Spin N → ℝ)} {C r X v : ℝ} {F : Spin N → ℝ}

def spatial (F : Spin N → ℝ) (σ : DyadicTorus k → Spin N) : ℝ :=
  (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (σ y)

def fluctuation (F : Spin N → ℝ) (i : ℕ) (x : DyadicTorus k) (σ : DyadicTorus k → Spin N) : ℝ :=
  block (2 ^ i) (fun y => F (σ y)) x - spatial F σ

theorem fluctuation_continuous (hF : Continuous F) (i : ℕ) (x : DyadicTorus k) :
    Continuous (fluctuation F i x) := (continuous_block hF _ x).sub (continuous_spatial hF)

theorem spatial_continuous (hF : Continuous F) : Continuous (spatial (k := k) F) :=
  continuous_spatial hF

theorem decompose (hν : Regular ν A C r) (hC : 0 < C) (hF : F ∈ A)
    (i : ℕ) (x : DyadicTorus k) (σ : DyadicTorus k → Spin N) :
    centered (Expectation.prior ν) (signal F x) σ =
      local_difference F (2 ^ i) x σ + fluctuation F i x σ +
        centered (Expectation.prior ν) (spatial F) σ := by
  have he : Expectation.prior ν (signal F x) = Expectation.prior ν (spatial F) :=
    hν.mean_site hC hF x
  rw [centered, centered, he, local_difference, fluctuation, signal]
  ring

structure Scale (k i : ℕ) (X : ℝ) : Prop where
  positive : 0 < X
  le : i ≤ k + 2
  upper : (2 : ℝ) ^ i ≤ X⁻¹
  lower : i = k + 2 ∨ 1 ≤ 2 * X * (2 : ℝ) ^ i

theorem exists_scale (k : ℕ) (hX : 0 < X) (hX1 : X ≤ 1) : ∃ i, Scale k i X := by
  by_cases h : (2 : ℝ) ^ (k + 2) ≤ X⁻¹
  · exact ⟨_, hX, le_rfl, h, .inl rfl⟩
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((one_le_inv₀ hX).mpr hX1) (one_lt_two (α := ℝ))
  have hle : i < k + 2 := by
    by_contra hn
    exact h ((pow_le_pow_right₀ one_le_two (not_lt.mp hn)).trans hi)
  refine ⟨i,hX,hle.le,hi,.inr ?_⟩
  have hm := mul_lt_mul_of_pos_right hi' hX
  rw [inv_mul_cancel₀ hX.ne', pow_succ] at hm
  linarith

theorem Scale.exp_bound (h : Scale k i X) (hν : Regular ν A C r) (hC : 0 < C)
    (hF : F ∈ A) (x : DyadicTorus k) {z : ℝ} (hz : z ^ 2 = X⁻¹) :
    Expectation.prior ν (fun σ => Real.exp (z * fluctuation F i x σ)) ≤ Real.exp (242 * C) := by
  rcases h.lower with he | hR
  · subst i
    have hz₀ (σ : DyadicTorus k → Spin N) : fluctuation F (k + 2) x σ = 0 := by
      rw [fluctuation, block_full, spatial, sub_self]
    simp only [hz₀, mul_zero, Real.exp_zero, Expectation.const]
    exact Real.one_le_exp (by positivity)
  · refine (hν.table hC hF h.le x z).trans (Real.exp_le_exp.mpr ?_)
    have hX := h.positive
    rw [hz]
    have ht : 121 / (2 : ℝ) ^ i * X⁻¹ ≤ 242 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hX, div_le_iff₀ (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_left ht hC.le]

def correction (ν : Expectation (DyadicTorus k → Spin N)) (v X : ℝ)
    (F : Spin N → ℝ) (i : ℕ) (x : DyadicTorus k) (σ : DyadicTorus k → Spin N) : ℝ :=
  64 * X * v * (Real.exp ((Real.sqrt X)⁻¹ * fluctuation F i x σ) +
    Real.exp (-(Real.sqrt X)⁻¹ * fluctuation F i x σ)) +
      4 * centered ν (spatial F) σ ^ 2

theorem correction_continuous (M : Expectation (DyadicTorus k → Spin N)) (v X : ℝ)
    (hF : Continuous F) (i : ℕ) (x : DyadicTorus k) :
    Continuous (correction M v X F i x) := by
  have hc := fluctuation_continuous hF i x
  have hd := continuous_centered M _ (spatial_continuous hF)
  unfold correction
  fun_prop

theorem correction_eq (M E : Expectation (DyadicTorus k → Spin N)) (v X : ℝ)
    (hF : Continuous F) (i : ℕ) (x : DyadicTorus k) :
    E (correction M v X F i x) =
    64 * X * v * (E (fun σ => Real.exp ((Real.sqrt X)⁻¹ * fluctuation F i x σ)) +
      E (fun σ => Real.exp (-(Real.sqrt X)⁻¹ * fluctuation F i x σ))) +
        4 * E (fun σ => centered M (spatial F) σ ^ 2) := by
  have hc := fluctuation_continuous hF i x
  have he (t : ℝ) : Continuous fun σ => Real.exp (t * fluctuation F i x σ) := (hc.const_mul _).rexp
  have ht : Continuous fun σ => centered M (spatial F) σ ^ 2 :=
    (continuous_centered M _ (spatial_continuous hF)).pow 2
  let z := (Real.sqrt X)⁻¹
  have he' : Continuous fun σ => Real.exp (z * fluctuation F i x σ) +
      Real.exp (-z * fluctuation F i x σ) := (he z).add (he (-z))
  unfold correction
  rw [E.add (he'.const_mul _) (ht.const_mul _), E.mul _ he', E.mul _ ht, E.add (he z) (he (-z))]

theorem Scale.correction_bound (hs : Scale k i X) (hν : Regular ν A C r) (hC : 0 < C)
    (hF : F ∈ A) (hv : 0 < v) (x : DyadicTorus k) :
    Expectation.prior ν (correction (Expectation.prior ν) v X F i x) ≤
      128 * Real.exp (242 * C) * X * v + 4 * r := by
  have hX := hs.positive
  have hz : (Real.sqrt X)⁻¹ ^ 2 = X⁻¹ := by rw [inv_pow, Real.sq_sqrt hX.le]
  have ha := hs.exp_bound hν hC hF x hz
  have hb := hs.exp_bound hν hC hF x ((neg_sq _).trans hz)
  have hc : Expectation.prior ν (fun σ => centered (Expectation.prior ν) (spatial F) σ ^ 2) ≤ r :=
    hν.spatial F hF
  rw [correction_eq _ _ _ _ (hν.continuous F hF)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hc (by norm_num))
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ 64 * X * v)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
