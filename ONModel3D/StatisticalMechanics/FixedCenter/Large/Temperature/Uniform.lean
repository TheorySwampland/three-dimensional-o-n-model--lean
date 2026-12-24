module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Power
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Rotation

/-! The exponent 1/125 for at least three components with one constant on a
compact interval of inverse temperatures, uniform-phase-diagram/ordering/bubble.md,
(1). The temperature enters the constant only through a lower bound on the
stiffness in the Gaussian domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory Filter LeeYang PhaseDiagram PhaseDiagram.Periodic StatMech.FrontierA Response
open scoped Topology

variable {N : ℕ+} {r₀ r₁ : ℝ}

/-- The power bound on dyadic tori, with a constant common to an interval of
inverse temperatures. -/
def DyadicPower (N : ℕ+) (r₀ r₁ θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc r₀ r₁, spontaneousMagnetization N β = 0 →
    ∀ (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ᶠ k in atTop, level β (dyadicProjection k) e h ≤ C * h^θ

/-- The transverse square sum, uniformly in the temperature. -/
theorem exists_pair_sum_sq_le (hr : 0 < r₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ β ∈ Set.Icc r₀ r₁, ∀ (k : ℕ) (e a : Fin N) (h : ℝ), a ≠ e → 0 < h →
      ∑ x, pair β (dyadicProjection k) e a h x ^ 2 ≤
        K * (Real.sqrt (level β (dyadicProjection k) e h / h) +
          (level β (dyadicProjection k) e h / h)^2 / Fintype.card (DyadicTorus k)) := by
  obtain ⟨K, hK, hb⟩ := exists_sum_sq_le r₀⁻¹ (inv_nonneg.mpr hr.le)
  refine ⟨K, hK, fun β hβ' k e a h ha hh => ?_⟩
  have hβ : 0 < β := hr.trans_le hβ'.1
  let X := level β (dyadicProjection k) e h / h
  have hn := pair_nonneg β (dyadicProjection k) hβ.le ha hh
  have h1 : ∑ x, pair β (dyadicProjection k) e a h x ^ 2 ≤ X := by
    rw [show X = _ from (sum_pair β (dyadicProjection k) ha hh).symm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_of_le_one_left (hn x) ((le_abs_self _).trans (abs_pair_le_one β _ x))
  have hX : 0 ≤ X := (Finset.sum_nonneg fun x _ => sq_nonneg _).trans h1
  rcases hX.eq_or_lt with h0 | hpos
  · refine (h1.trans_eq h0.symm).trans ?_
    positivity
  refine hb k _ X hpos h1 (fun χ => ?_) fun χ hχ => ?_
  · rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (coefficient_le hβ.le ha hh χ) 2
  · rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ((coefficient_le_inverse hβ χ hχ).trans ?_) 2
    exact div_le_div_of_nonneg_right (inv_anti₀ hr hβ'.1)
      (isingTorusCharacterDispersion_pos_of_ne_zero χ hχ).le

/-- The response for one direction of the field, uniformly in the temperature. -/
theorem exists_axis_bound (hN : 2 ≤ N.val) (hr : 0 < r₀) {e b c : Fin N}
    (hbe : e ≠ b) (hcb : c ≠ b) (hce : c ≠ e) (hP : ∀ β : ℝ, 0 ≤ β → Projected β e b c) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc r₀ r₁, spontaneousMagnetization N β = 0 → ∀ h : ℝ, 0 < h →
      h ≤ 1 → ∀ᶠ k in atTop, level β (dyadicProjection k) e h ≤ C * h^(1/125:ℝ) := by
  obtain ⟨K, hK, hsum⟩ := exists_pair_sum_sq_le (N := N) (r₁ := r₁) hr
  let L := 72 * (N:ℕ) * K^(1/18:ℝ)
  have hL : 0 < L := by
    have : (0:ℝ) < (N:ℕ) := by exact_mod_cast N.pos
    positivity
  let C := (2 * L)^(36/125:ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun β hβ' hz h hh h1 => ?_⟩
  have hβ : 0 < β := hr.trans_le hβ'.1
  let q := C * h^(1/125:ℝ)
  have hq : 0 < q := by positivity
  obtain ⟨s, hs, hsh, hgap⟩ := exists_gap_le (N := N) hβ hz (p := dyadicProjection)
    eventually_dyadic_injOn e c (ε := q^4/2) (by positivity) hh
  have hv : ∀ᶠ k in atTop, 1 / (s * Fintype.card (DyadicTorus k)) ≤ Real.sqrt (s * q) := by
    have ht : Tendsto (fun k => 1 / (s * (Fintype.card (DyadicTorus k) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_card.const_mul_atTop hs)
    exact (ht.eventually_lt_const (Real.sqrt_pos.mpr (by positivity))).mono fun k hk => hk.le
  filter_upwards [hgap, hv] with k hk hvk
  by_contra hc
  let m := level β (dyadicProjection k) e h
  have hqm : q < m := lt_of_not_ge hc
  have hm : 0 < m := hq.trans hqm
  have hinc := gap_increase hN hβ.le hbe hcb hce (hP β hβ.le) (paired hβ.le hbe hcb hce) hK k
    (fun t ht => hsum β hβ' k e c t hce ht) hs hsh h1 rfl hm
      (hvk.trans (Real.sqrt_le_sqrt (by gcongr)))
  have hlow := level_pow_le (dyadicProjection k) hβ.le hh.le hce.symm (a := c)
  have h4 : q^4 ≤ m^4 := pow_le_pow_left₀ hq.le hqm.le 4
  have h5 : m^4 ≤ 2 * L * m^(19/36:ℝ) * h^(1/36:ℝ) := by
    have : m^4 ≤ q^4/2 + L * m^(19/36:ℝ) * h^(1/36:ℝ) := (hlow.trans hinc).trans (by
      have := add_le_add_right hk (L * m^(19/36:ℝ) * h^(1/36:ℝ))
      linarith)
    linarith
  have h6 : m^(125/36:ℝ) ≤ 2 * L * h^(1/36:ℝ) := by
    have h7 : m^4 = m^(19/36:ℝ) * m^(125/36:ℝ) := by
      rw [← Real.rpow_add hm, ← Real.rpow_natCast]
      norm_num
    rw [h7] at h5
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hm (19/36))
    linarith
  have h8 : m ≤ (2 * L)^(36/125:ℝ) * h^(1/125:ℝ) := by
    have h9 := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0:ℝ) ≤ 36/125)
    rw [← Real.rpow_mul hm.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hh.le] at h9
    norm_num at h9 ⊢
    exact h9
  have h10 : 0 < h^(1/125:ℝ) := by positivity
  have h11 : q = (2 * L)^(36/125:ℝ) * h^(1/125:ℝ) + h^(1/125:ℝ) := by
    simp only [q, C]
    ring
  linarith

/-- The exponent 1/125 for at least three components. -/
theorem dyadicPower_of_three_le (hN : 3 ≤ N.val) (hr : 0 < r₀) :
    DyadicPower N r₀ r₁ (1/125) := by
  have hex (e : Fin N) : ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc r₀ r₁, spontaneousMagnetization N β = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∀ᶠ k in atTop, level β (dyadicProjection k) e h ≤ C * h^(1/125:ℝ) := by
    have hu : (Finset.univ : Finset (Fin N)).card = N.val := by simp
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({e} : Finset (Fin N))) (t := Finset.univ) (by
        rw [hu, Finset.card_singleton]
        omega)
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({e, b} : Finset (Fin N))) (t := Finset.univ) (by
        rw [hu]
        exact Finset.card_le_two.trans_lt (by omega))
    rw [Finset.mem_singleton] at hb
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact exists_axis_bound (by omega) hr (Ne.symm hb) hc.2 hc.1
      fun β hβ => Projection.projected hβ (Ne.symm hb) hc.2 hc.1
  choose C hC hb using hex
  let M := ∑ e, C e
  have hM (e) : C e ≤ M := Finset.single_le_sum (fun e _ => (hC e).le) (Finset.mem_univ e)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun e _ => (hC e).le
  refine ⟨M + 1, by positivity, fun β hβ hz e h hh h1 => ?_⟩
  filter_upwards [hb e β hβ hz h hh h1] with k hk
  refine hk.trans (mul_le_mul_of_nonneg_right ((hM e).trans (by linarith)) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
