module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Instance
public import Mathlib.Analysis.MeanInequalities

/-! Reading the potential at the representatives keeps its limits, and it has local
gradients of every order below two, continuity/macro-potential.md section on
compactness.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ} {C : ℝ} {R M : ℕ}
  {V : Site → Ω → ℝ} {W : LatticeBond → Ω → ℝ}

theorem box_card_le (M : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((box (M * R)).card : ℝ) ≤ (2 * M + 1) ^ 3 * R ^ 3 := by
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [Pressure.box_card, ← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

private theorem young {g D p : ℝ} {n : ℕ} (hg : 0 ≤ g) (hD : 1 ≤ D) (hp : 1 ≤ p) (hp' : p < 2)
    (hn : p / (2 - p) ≤ n) : g ^ p ≤ g ^ 2 / D + D ^ n := by
  have h2 : 0 < 2 - p := by linarith
  have hD0 : 0 < D := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := (2 - p) / 2)
    (p₁ := g ^ 2 / D) (p₂ := D ^ (p / (2 - p))) (by positivity) (by positivity) (by positivity)
    (by positivity) (by ring)
  have e1 : (g ^ 2 / D) ^ (p / 2) * (D ^ (p / (2 - p))) ^ ((2 - p) / 2) = g ^ p := by
    rw [Real.div_rpow (sq_nonneg _) hD0.le, ← Real.rpow_natCast, ← Real.rpow_mul hg,
      ← Real.rpow_mul hD0.le]
    have a1 : ((2:ℕ):ℝ) * (p / 2) = p := by push_cast; ring
    have a2 : p / (2 - p) * ((2 - p) / 2) = p / 2 := by field_simp
    rw [a1, a2]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hD0 _).ne'
  rw [e1] at h
  have h3 : D ^ (p / (2 - p)) ≤ D ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hD hn
  have h4 : p / 2 * (g ^ 2 / D) ≤ 1 * (g ^ 2 / D) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : (2 - p) / 2 * D ^ (p / (2 - p)) ≤ 1 * D ^ (p / (2 - p)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem Smooth.slope_power (h : Smooth μ m C R V W) {p : ℝ} (hp : 1 ≤ p) (hp' : p < 2)
    (hR : 1 ≤ R) (M : ℕ) :
    ∑ x ∈ box (M * R), ∑ i : Fin 3, ∫ ω, (R * |V (x + Pi.single i 1) ω - V x ω|) ^ p ∂μ ≤
      (C + 3 * (2 * M + 1) ^ 3 * m ⌈p / (2 - p)⌉₊) * R ^ 3 := by
  let n := ⌈p / (2 - p)⌉₊
  have hn : p / (2 - p) ≤ n := Nat.le_ceil _
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hi (e : LatticeBond) : Integrable (fun ω => (V (target e) ω - V e.1 ω) ^ 2 / W e ω) μ := by
    have hd := (h.field (target e)).sub (h.field e.1)
    refine ((hd.mul hd).div (h.weight e) (h.one_le e)).integrable_one.congr
      (.of_forall fun ω => ?_)
    change _ * _ / _ = _ ^ 2 / _
    rw [sq]
  have key (e : LatticeBond) : ∫ ω, (R * |V (target e) ω - V e.1 ω|) ^ p ∂μ ≤
      R ^ 2 * ∫ ω, (V (target e) ω - V e.1 ω) ^ 2 / W e ω ∂μ + m n := by
    refine le_trans ?_ (add_le_add le_rfl ((h.weight e).le n))
    rw [← integral_const_mul, ← integral_add ((hi e).const_mul _) ((h.weight e).integrable n)]
    refine integral_mono_of_nonneg (.of_forall fun ω => by positivity)
      (((hi e).const_mul _).add ((h.weight e).integrable n)) ?_
    filter_upwards [h.one_le e] with ω hω
    refine (young (by positivity) hω hp hp' hn).trans (le_of_eq ?_)
    rw [mul_pow, sq_abs, abs_of_nonneg (by linarith : 0 ≤ W e ω)]
    ring
  have h1 : ∑ x ∈ box (M * R), ∑ i : Fin 3,
      ∫ ω, (R * |V (x + Pi.single i 1) ω - V x ω|) ^ p ∂μ =
        ∑ e ∈ box (M * R) ×ˢ (Finset.univ : Finset (Fin 3)),
          ∫ ω, (R * |V (target e) ω - V e.1 ω|) ^ p ∂μ :=
    (Finset.sum_product (box (M * R)) Finset.univ
      fun e : LatticeBond => ∫ ω, (R * |V (target e) ω - V e.1 ω|) ^ p ∂μ).symm
  rw [h1]
  refine (Finset.sum_le_sum fun e _ => key e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]
  have h2 := mul_le_mul_of_nonneg_left (h.slope (box (M * R) ×ˢ (Finset.univ : Finset (Fin 3))))
    (sq_nonneg (R:ℝ))
  have h3 := mul_le_mul_of_nonneg_right (box_card_le M hR) ((h.weight (0, 0)).nonneg n)
  push_cast
  calc _ ≤ (R:ℝ) ^ 2 * (C * R) + 3 * ((2 * M + 1) ^ 3 * R ^ 3 * m n) := by linarith
    _ = _ := by ring

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {π : SpinConfiguration N → Site → Site} {D : LatticeBond → SpinConfiguration N → ℝ}

/-- The gradients at the representatives, of every order below two. -/
theorem slopeBound (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν) (ht : LowerTail β E ν)
    (hr : Represents β E ν π D) : SlopeBound β E ν π := by
  intro L M p hp hp'
  obtain ⟨m₂, b, B, G, hF⟩ := hr.frame hβ ht
  obtain ⟨m, C, hU⟩ := exists_rough hm he L
  refine ⟨G * C + 3 * (2 * M + 1) ^ 3 * (moved b B m ⌈p / (2 - p)⌉₊ + m₂ ⌈p / (2 - p)⌉₊),
    fun R hR Q g hg => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact ((hU R hR Q g hg).smooth hR hF.elliptic hF.nearby hF.weighted hF.nonneg
    hF.detoured).slope_power hp hp' hR M

/-- The potential and its reading at the representatives have the same limits. -/
theorem sameLimit (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν) (ht : LowerTail β E ν)
    (hr : Represents β E ν π D) : SameLimit β E ν π := by
  intro L M q hq η hη
  obtain ⟨m₂, b, B, G, hF⟩ := hr.frame hβ ht
  obtain ⟨m, C, hU⟩ := exists_rough hm he L
  filter_upwards [exists_near_power hF.elliptic hF.nearby m C ((2 * M + 1) ^ 3) (by positivity) hq hη,
    eventually_ge_atTop 1] with R hR hR1 Q g hg
  rw [div_le_iff₀ (by positivity)]
  exact hR _ (hU R hR1 Q g hg) _ (box_card_le M hR1)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
