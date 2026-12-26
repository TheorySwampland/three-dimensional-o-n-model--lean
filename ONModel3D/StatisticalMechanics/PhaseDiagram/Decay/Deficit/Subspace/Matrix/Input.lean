module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Along

/-! Common constants for the cross blocks and the residual prediction in the two-column identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Filter Table.Partition

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b c C B : ℝ} {R r g W k n : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- Common normalization of the full-box estimates on cross cumulants and
the prediction of the remaining single Appell table. -/
def Control (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (M : Mesh A R r p ε) (k : ℕ) (b c B : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 4*r →
    ∀ (D : Finset (Fin n)) (d : Fin n → ℕ) (H : Fin n → Site → Site → ℝ),
      (∀ u ∈ D, High (origin p) (d u) k (9*b) (H u) ∧ 8*d u ≤ M.g) →
      (∀ u ∉ D, d u = 1 ∧ H u = diagonal) →
      let cost := ((r:ℝ)^B)^n * ∏ u ∈ D, ((d u:ℝ)/R)^c
      (∀ (s : Fin n → Prop) [DecidablePred s], (∃ u, s u) → (∃ u, ¬ s u) →
        Bound (bend s (fun y : Fin n → ↥(front₀ p 0 R R) =>
          rows (fun _ => origin p) d H (Tensor.joint (state ν.toMeasure) (signalAt i j ν R))
            (fun u => (y u).val))) cost) ∧
      squareNorm ν 2 (fun _ => M.box)
        (Mirror.Small.prediction i j ν R p (fun _ => origin p) d H) ≤ cost

theorem Scales.large_cost (h : Scales A R r g W) (hC : 1 ≤ C) (hc : 4*C ≤ r)
    (hn : 1 ≤ n) (hn' : n ≤ 4*r) {D x : ℝ} (hD : (A+4)*max 0 D ≤ B)
    (hx : 1 ≤ x) (hx' : x ≤ (R:ℝ)/g) :
    (C * n * x)^(D*n) ≤ ((r:ℝ)^B)^n := by
  have h₀ := cast_one h.r_pos
  have h₁ := zero_lt_one.trans_le h₀
  have hn₁ : (n:ℝ) ≤ 4*r := by exact_mod_cast hn'
  have hf : C*n ≤ (r:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two, sq]
    calc C * (n:ℝ) ≤ C * (4*r) := mul_le_mul_of_nonneg_left hn₁ (by linarith)
      _ = 4*C * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc h₁.le
  have hg : C * n * x ≤ (r:ℝ)^(A+4) :=
    exp_mul h.r_pos hf (hx'.trans h.ratio_le) (zero_le_one.trans hx) (by linarith)
  have hge : 1 ≤ C * n * x :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (cast_one hn)) hx
  rw [Real.rpow_mul_natCast (zero_le_one.trans hge)]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (Real.rpow_le_rpow_of_exponent_le hge (le_max_right 0 D)).trans
    ((Real.rpow_le_rpow (zero_le_one.trans hge) hg (le_max_left 0 D)).trans ?_)
  rw [← Real.rpow_mul h₁.le]
  exact exp_mono h.r_pos hD

theorem degree_two {n : ℕ} {s : Fin n → Prop} (h₁ : ∃ i, s i) (h₂ : ∃ i, ¬ s i) :
    2 ≤ n := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  have : i ≠ j := fun e => hj (e ▸ hi)
  omega

/-- The rough constants may depend on A and on the fixed degree but the gain
in each active slot is independent of the order of the table. -/
theorem control (hf : FineCoarse i j ν) (hz : FineZero i j ν) :
    ∃ c > (0:ℝ), ∃ k₀ : ℕ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ A ≥ (10:ℝ), ∃ B ≥ (0:ℝ),
        Along i j ν η C₀ fun R r => ∀ {p : ℤ} {ε : ℝ} (M : Mesh A R r p ε),
          Control i j ν M k b c B := by
  obtain ⟨u, hu, ku, ηu, hηu, hf⟩ := hf
  obtain ⟨v, hv, D, kv, ηv, hηv, hz⟩ := hz
  refine ⟨min u v, lt_min hu hv, max ku kv, min ηu ηv, lt_min hηu hηv,
    fun η hη hη' C₀ b k hk A hA => ?_⟩
  obtain ⟨E, C, hC, hC'⟩ := hf η hη (hη'.trans (min_le_left _ _)) C₀ (9*b) k (le_of_max_le_left hk)
    2 le_rfl
  obtain ⟨C', hc, hc'⟩ := hz η hη (hη'.trans (min_le_right _ _)) C₀ (9*b) k (le_of_max_le_right hk)
  let B := max ((A+4)*max 0 E) ((A+4)*max 0 D)
  have hB : 0 ≤ B := le_max_of_le_left
    (mul_nonneg (by linarith : 0 ≤ A+4) (le_max_left _ _))
  have hu' : ∀ᶠ r : ℕ in atTop, 4*C ≤ (r:ℝ) ∧ 4*C' ≤ r :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))
  refine ⟨B, hB, (((Along.radius hC').both (Along.radius hc')).both
    (Along.order hu')).mono ?_⟩
  rintro R r ⟨⟨he, hd⟩, h₁, h₂⟩ p ε M n hn hn' T d H ht ht'
  have h := M.scales
  have ha (a) (ha : a ∈ T) : d a ≤ R := by
    have hg := h.g_le
    have := (ht a ha).2
    omega
  have hp (z : ℝ) (hz : min u v ≤ z) :
      (∏ a ∈ T, ((d a:ℝ)/R)^z) ≤ ∏ a ∈ T, ((d a:ℝ)/R)^min u v := by
    refine prod_le_prod₀ (fun _ _ => by positivity) fun a h₃ => ?_
    have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr h.radius
    exact Real.rpow_le_rpow_of_exponent_ge
      (div_pos (Nat.cast_pos.mpr (ht a h₃).1.side) hR₀)
      ((div_le_one hR₀).mpr (Nat.cast_le.mpr (ha a h₃))) hz
  have hg : 1 ≤ (R:ℝ)/M.g :=
    (one_le_div (Nat.cast_pos.mpr h.first)).mpr (Nat.cast_le.mpr h.g_le)
  constructor
  · intro s _ hs hs'
    have hh := hd (origin p) p n (degree_two hs hs') T d H
      (fun a h => ⟨(ht a h).1, ha a h⟩) ht' s hs hs'
    refine hh.mono (mul_le_mul ?_ (hp v (min_le_right _ _)) (by positivity) (by positivity))
    simpa only [mul_one] using h.large_cost hc h₂ hn hn' (le_max_right _ _) le_rfl hg
  · have hh := he M.g h.first h.g_le p (origin p) n hn T d H ht ht'
    exact hh.trans (mul_le_mul
      (h.large_cost hC h₁ hn hn' (le_max_left _ _) hg le_rfl) (hp u (min_le_left _ _))
        (by positivity) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
