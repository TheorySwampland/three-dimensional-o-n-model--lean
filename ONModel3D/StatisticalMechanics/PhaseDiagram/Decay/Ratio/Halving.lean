module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Triangle
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Disjoint intervals of scales on which the second charge halves have summable
reciprocal logarithms of their lengths, non-gaussianity/summable/triangle.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Filter Finset MeasureTheory
open Duration (Window two)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ e : ℕ → ℝ}

/-- Consecutive scales have asymptotically equal amplitudes of the second charge,
plateau/drift.md. -/
def Steady (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  Tendsto (fun n => relative i j ν (n + 1) / relative i j ν n) atTop (𝓝 1)

/-- A late halving takes arbitrarily many steps. -/
theorem long_of_steady {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hu : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1)) (L : ℕ) :
    ∀ᶠ a in atTop, ∀ b, a < b → u b ≤ u a / 2 → a + L < b := by
  -- each ratio is at least `q`, where `q ^ L` exceeds one half
  obtain ⟨q, hq0, hq1, hqL⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 1 / 2 < q ^ L := by
    have hc : Tendsto (fun q : ℝ => q ^ L) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((continuous_pow L).tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
    have h1 := (hc.eventually (lt_mem_nhds (by norm_num : (1:ℝ) / 2 < 1))).and
      ((eventually_nhdsWithin_of_forall fun x hx => hx : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1).and
        (nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))))
    obtain ⟨q, h1, h2, h3⟩ := h1.exists
    exact ⟨q, h3, h2, h1⟩
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hu.eventually (lt_mem_nhds hq1))
  filter_upwards [eventually_ge_atTop A] with a ha b hab hb
  have hpos (n : ℕ) (hn : A ≤ n) : 0 < u n := by
    refine lt_of_le_of_ne (h0 n) fun h => ?_
    have := hA n hn
    rw [← h, div_zero] at this
    linarith
  by_contra hbL
  have key (k : ℕ) : q ^ k * u a ≤ u (a + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := (lt_div_iff₀ (hpos (a + k) (by omega))).mp (hA (a + k) (by omega))
      calc q ^ (k + 1) * u a = q * (q ^ k * u a) := by ring
        _ ≤ q * u (a + k) := mul_le_mul_of_nonneg_left ih hq0.le
        _ ≤ _ := h2.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have h3 := key (k + 1)
  have h4 : q ^ L ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have h5 := hpos a ha
  rw [← add_assoc] at h3
  nlinarith

/-- The costs of disjoint intervals are summable. -/
theorem summable_interval (h0 : ∀ l, 0 ≤ μ l) (hμ : Summable μ) {a b : ℕ → ℕ}
    (hd : Pairwise fun k l => Disjoint (Ico (a k) (b k)) (Ico (a l) (b l))) :
    Summable fun k => ∑ l ∈ Ico (a k) (b k), μ l := by
  refine summable_of_sum_le (fun k => sum_nonneg fun l _ => h0 l) (c := ∑' l, μ l) fun s => ?_
  rw [← sum_biUnion fun k _ l _ hkl => hd hkl]
  exact hμ.sum_le_tsum _ fun l _ => h0 l

/-- The sum over the halvings of the second charge, triangle.md. -/
theorem halving (hr : IsReflectionPositiveState ν.toMeasure) (hp : Positive i j ν)
    (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ) (hh : Hilbert i j ν)
    (hm : Moderate i j ν) (hg : ∀ n, 0 ≤ relative i j ν n) (hu : Steady i j ν)
    (hD : Drop i j ν) {a b : ℕ → ℕ} (hab : ∀ k, a k < b k)
    (hd : Pairwise fun k l => Disjoint (Ico (a k) (b k)) (Ico (a l) (b l)))
    (hb : ∀ k, relative i j ν (b k) ≤ relative i j ν (a k) / 2) :
    Summable fun k => 1 / Real.log (2 + (b k - a k : ℕ)) := by
  obtain ⟨C, hC, hbound⟩ := triangle hr hp hc ht hs hh hm 2
  obtain ⟨κ, hκ, hD⟩ := hD
  have h0 (l : ℕ) : 0 ≤ μ l := (hc.error l).trans (hc.left l)
  have hinj : Function.Injective a := fun k l hkl => by
    by_contra hne
    refine disjoint_left.mp (hd hne) (mem_Ico.mpr ⟨le_rfl, hab k⟩) (mem_Ico.mpr ⟨hkl.ge, ?_⟩)
    exact hkl ▸ hab l
  have hinf := hinj.nat_tendsto_atTop
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * C / κ)
  have hS := ((summable_interval h0 hc.summable hd).mul_left (2 * C / κ))
  refine Summable.of_norm_bounded_eventually_nat hS ?_
  filter_upwards [hinf.eventually hD, hinf.eventually (long_of_steady hg hu L)] with k h1 h2
  obtain ⟨p, hS, h1⟩ := h1 (b k) (hab k) (hb k)
  have h2 := h2 (b k) (hab k) (hb k)
  have h3 := h1.trans (hbound p (a k) (b k) hS (hab k).le)
  have hl := half_le_log (b k - a k)
  have hn : (L:ℝ) ≤ ((b k - a k : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ b k - a k)
  set n := b k - a k
  have hlog : Real.log (2 + n) ≤ 1 + n := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 + n)
    linarith
  have hsmall : C * Real.log (2 + n) * ((1 + n : ℝ) ^ 2)⁻¹ ≤ κ / 2 := by
    calc _ ≤ C * (1 + n) * ((1 + n : ℝ) ^ 2)⁻¹ := by gcongr
      _ = C / (1 + n) := by field_simp
      _ ≤ κ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ hκ).mp (hL.trans hn)
        nlinarith
  rw [mul_add] at h3
  have hlp : 0 < Real.log (2 + n) := by linarith
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hlp, div_mul_eq_mul_div,
    div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
