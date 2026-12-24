module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Displace
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Layer
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Power

/-! The increments of a random array with bounded moments and a weighted energy of
the order of the scale. Their mean square on a slab is of the order of the
relative thickness, with a small factor for small displacements,
continuity/scalar-variance/slice.md (8).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' : ℕ → ℝ} {C : ℝ} {R : ℕ}
  {V : Site → Ω → ℝ} {W : LatticeBond → Ω → ℝ}

/-- The bounds for the moments of a sum of two variables with moments m. -/
def twice (m : ℕ → ℝ) (q : ℕ) : ℝ := 2 ^ q * (m q + m q)

theorem Moderate.div {f g : Ω → ℝ} (hf : Moderate μ m f) (hg : Moderate μ m' g)
    (h1 : ∀ᵐ ω ∂μ, 1 ≤ g ω) : Moderate μ m fun ω => f ω / g ω := by
  refine hf.of_le ?_ ?_
  · simp only [div_eq_mul_inv]
    exact hf.measurable.mul hg.measurable.aemeasurable.inv.aestronglyMeasurable
  · filter_upwards [h1] with ω h
    rw [abs_div, abs_of_pos (by linarith : 0 < g ω)]
    exact div_le_self (abs_nonneg _) h

private theorem titu {p q u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (p - q) ^ 2 / (u + v) ≤ p ^ 2 / u + q ^ 2 / v := by
  rw [div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (p * v + q * u), mul_pos hu hv]

namespace Smooth

theorem shift_slope (h : Smooth μ m C R V W) (k : Site) (F : Finset LatticeBond) :
    ∑ e ∈ F, ∫ ω, ((V (target e + k) ω - V (target e) ω) - (V (e.1 + k) ω - V e.1 ω)) ^ 2 /
      (W (e.1 + k, e.2) ω + W e ω) ∂μ ≤ 2 * (C * R) := by
  let f : LatticeBond ↪ LatticeBond := ⟨fun e => (e.1 + k, e.2), fun x y h =>
    Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  have ht (e : LatticeBond) : target (e.1 + k, e.2) = target e + k := by
    change e.1 + k + Pi.single e.2 1 = e.1 + Pi.single e.2 1 + k
    abel
  have hs := h.slope (F.map f)
  rw [Finset.sum_map] at hs
  have hsq (e : LatticeBond) : Integrable (fun ω => (V (target e) ω - V e.1 ω) ^ 2 / W e ω) μ := by
    have hd := (h.field (target e)).sub (h.field e.1)
    refine (((hd.mul hd).div (h.weight e) (h.one_le e)).integrable_one).congr
      (.of_forall fun ω => ?_)
    change _ * _ / _ = _ ^ 2 / _
    rw [sq]
  refine (Finset.sum_le_sum fun e _ => ?_).trans
    ((Finset.sum_add_distrib.trans_le (add_le_add hs (h.slope F))).trans_eq (two_mul _).symm)
  rw [← integral_add (hsq _) (hsq _)]
  refine integral_mono_of_nonneg ?_ ((hsq _).add (hsq _)) ?_
  · filter_upwards [h.one_le e, h.one_le (e.1 + k, e.2)] with ω h1 h2
    exact div_nonneg (sq_nonneg _) (by linarith)
  · filter_upwards [h.one_le e, h.one_le (e.1 + k, e.2)] with ω h1 h2
    have h3 : 0 < W (f e) ω := lt_of_lt_of_le one_pos h2
    refine le_trans (le_of_eq ?_) (titu h3 (by linarith))
    change _ = (V (target (e.1 + k, e.2)) ω - V (e.1 + k) ω - _) ^ 2 / _
    rw [ht]
    congr 2
    ring

/-- The weighted mean square of the sums of increments over the bonds of a box. -/
theorem shift_weight (h : Smooth μ m C R V W) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (k : Site)
    {Q : Finset Site} (hQ : (Q.card : ℝ) ≤ c * R ^ 3)
    (hS : ∑ x ∈ Q, ∫ ω, (V (x + k) ω - V x ω) ^ 2 ∂μ ≤ B * R ^ 3) :
    ∑ e ∈ Geometry.bondsIn Q, ∫ ω, (W (e.1 + k, e.2) ω + W e ω) *
      ((V (target e + k) ω - V (target e) ω) + (V (e.1 + k) ω - V e.1 ω)) ^ 2 ∂μ ≤
        √(36 * c * (twice m 4 + twice (twice m) 4)) * √B * R ^ 3 := by
  have hV (x : Site) : Moderate μ (twice m) fun ω => V (x + k) ω - V x ω :=
    (h.field _).sub (h.field _)
  have hT (e : LatticeBond) : Moderate μ (twice (twice m)) fun ω =>
      (V (target e + k) ω - V (target e) ω) + (V (e.1 + k) ω - V e.1 ω) := (hV _).add (hV _)
  have hW (e : LatticeBond) : Moderate μ (twice m) fun ω => W (e.1 + k, e.2) ω + W e ω :=
    (h.weight _).add (h.weight _)
  have m4 : 0 ≤ twice m 4 + twice (twice m) 4 :=
    add_nonneg ((hV 0).nonneg 4) ((hT (0, 0)).nonneg 4)
  let S (x : Site) := ∫ ω, (V (x + k) ω - V x ω) ^ 2 ∂μ
  have hS0 (x : Site) : 0 ≤ S x := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∑ e ∈ Geometry.bondsIn Q, ∫ ω,
      ((V (target e + k) ω - V (target e) ω) + (V (e.1 + k) ω - V e.1 ω)) ^ 2 ∂μ ≤
        12 * (B * R ^ 3) := by
    have hle (e : LatticeBond) : ∫ ω,
        ((V (target e + k) ω - V (target e) ω) + (V (e.1 + k) ω - V e.1 ω)) ^ 2 ∂μ ≤
          2 * S (target e) + 2 * S e.1 := by
      have hi (x : Site) := ((hV x).memLp_two.integrable_sq).const_mul 2
      refine (integral_mono (hT e).memLp_two.integrable_sq ((hi (target e)).add (hi e.1))
        fun ω => ?_).trans_eq ?_
      · change _ ≤ 2 * (V (target e + k) ω - V (target e) ω) ^ 2 +
          2 * (V (e.1 + k) ω - V e.1 ω) ^ 2
        nlinarith [sq_nonneg ((V (target e + k) ω - V (target e) ω) - (V (e.1 + k) ω - V e.1 ω))]
      · exact (integral_add (hi _) (hi _)).trans
          (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
    refine (Finset.sum_le_sum fun e _ => hle e).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have := Geometry.sum_bondsIn_fst (Q := Q) hS0
    have := Geometry.sum_bondsIn_snd (Q := Q) hS0
    linarith
  have h2 : ∑ e ∈ Geometry.bondsIn Q, ∫ ω, ((W (e.1 + k, e.2) ω + W e ω) *
      ((V (target e + k) ω - V (target e) ω) + (V (e.1 + k) ω - V e.1 ω))) ^ 2 ∂μ ≤
        3 * (c * R ^ 3) * (twice m 4 + twice (twice m) 4) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => ((hW e).mul (hT e)).integral_sq).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ m4
    have := Geometry.sum_bondsIn_fst (Q := Q) (F := fun _ => 1) fun _ => zero_le_one
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) ((sum_integral_mul_le _
    (fun e _ => (hT e).memLp_two) (fun e _ => ((hW e).mul (hT e)).memLp_two) h1 h2).trans ?_)
  · refine integral_mono_of_nonneg ?_ (((hT e).mul ((hW e).mul (hT e))).integrable_one.abs)
      (.of_forall fun ω => ?_)
    · filter_upwards [h.one_le e, h.one_le (e.1 + k, e.2)] with ω h1 h2
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · refine le_trans (le_of_eq ?_) (le_abs_self _)
      ring
  · refine sqrt_mul_sqrt_le (by positivity) (by positivity) (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB]
    ring

/-- The increments on a slab. -/
theorem exists_slab (m : ℕ → ℝ) (C : ℝ) {M : ℕ} (hM : 1 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {R : ℕ} {V : Site → Ω → ℝ} {W : LatticeBond → Ω → ℝ}, Smooth μ m C R V W → 1 ≤ R →
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ k : Site, (∀ i, |(k i : ℝ)| ≤ a ^ 8 * R) →
        ∀ (d : Fin 3) (s r : ℝ), 0 ≤ r → ∑ x ∈ slab (M * R) d s r,
          ∫ ω, (V (x + k) ω - V x ω) ^ 2 ∂μ ≤ K * a * (2 * r + 1) * R ^ 2 := by
  let c : ℝ := (2 * M + 1) ^ 3
  have hc : 0 ≤ c := by positivity
  let K₂ := √(3 * √(C * (c * m 1)) * (c * cubic m))
  let K₃ := √(36 * c * (twice m 4 + twice (twice m) 4)) * √K₂
  let K₅ := √(2 * C * K₃)
  refine ⟨K₂ + K₅, by positivity, fun {R V W} h hR a ha ha1 k hk d s r hr => ?_⟩
  have hC := h.energy_nonneg hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hQ : ((box (M * R)).card : ℝ) ≤ c * R ^ 3 := by
    rw [Pressure.box_card, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    linarith
  have h2 := h.shift_sq_le hR ha hc hk hQ
  have h3 := h.shift_weight hc (by positivity : 0 ≤ K₂ * a ^ 4) k hQ h2
  have h3' : √(K₂ * a ^ 4) = √K₂ * a ^ 2 := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), show a ^ 4 = (a ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [h3'] at h3
  have h4 := sum_integral_weight_le _ (f := fun e ω => (V (target e + k) ω - V (target e) ω) -
      (V (e.1 + k) ω - V e.1 ω))
    (fun e _ => ((h.field _).sub (h.field _)).sub ((h.field _).sub (h.field _)))
    (fun e _ => ((h.field _).sub (h.field _)).add ((h.field _).sub (h.field _)))
    (fun e _ => (h.weight _).add (h.weight _)) (fun e _ => by
      filter_upwards [h.one_le e, h.one_le (e.1 + k, e.2)] with ω h1 h2
      linarith) (h.shift_slope k (Geometry.bondsIn (box (M * R)))) h3
  have h5 : √(2 * (C * R)) * √(√(36 * c * (twice m 4 + twice (twice m) 4)) *
      (√K₂ * a ^ 2) * R ^ 3) ≤ K₅ * a * R ^ 2 := by
    refine sqrt_mul_sqrt_le (by positivity) (by positivity) (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h6 := slab_mean_le (V := fun x ω => V (x + k) ω - V x ω)
    (fun x => ((h.field _).sub (h.field _)).memLp_two) (M * R) d s hr
  have hn : (R:ℝ) ≤ 2 * ((M * R : ℕ) : ℝ) + 1 := by
    push_cast
    nlinarith
  have ha4 : a ^ 4 ≤ a := pow_le_of_le_one ha ha1 (by norm_num)
  have h7 : (2 * ((M * R : ℕ) : ℝ) + 1) * ∑ x ∈ slab (M * R) d s r,
      ∫ ω, (V (x + k) ω - V x ω) ^ 2 ∂μ ≤ (2 * ((M * R : ℕ) : ℝ) + 1) *
        ((K₂ + K₅) * a * (2 * r + 1) * R ^ 2) := by
    refine h6.trans ?_
    have e1 : K₂ * a ^ 4 * R ^ 3 ≤ (2 * ((M * R : ℕ) : ℝ) + 1) * (K₂ * a * R ^ 2) := by
      calc K₂ * a ^ 4 * R ^ 3 ≤ K₂ * a * R ^ 3 := by gcongr
        _ = R * (K₂ * a * R ^ 2) := by ring
        _ ≤ _ := by gcongr
    have e2 := h2.trans e1
    have e3 := mul_le_mul_of_nonneg_left (h4.trans h5)
      (by positivity : (0:ℝ) ≤ 2 * ((M * R : ℕ) : ℝ) + 1)
    refine (mul_le_mul_of_nonneg_left (add_le_add e2 e3) (by positivity)).trans_eq ?_
    ring
  exact le_of_mul_le_mul_left h7 (by positivity)

end Smooth

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
