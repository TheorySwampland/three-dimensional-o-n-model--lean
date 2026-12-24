module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Near
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Detour

/-! The increments of a rough random array on thin slabs, uniformly in the position
of the slab, in every finite order and with random weights,
continuity/scalar-variance/slice.md (8).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' m₂ : ℕ → ℝ} {b B G : ℝ} {M : ℕ}
  {c D : LatticeBond → Ω → ℝ} {π : Ω → Site → Site}

theorem slab_card_le (hM : 1 ≤ M) {R : ℕ} (d : Fin 3) (s : ℝ) {ε : ℝ} (hε : 1 ≤ ε * R) :
    ((slab (M * R) d s (ε * R)).card : ℝ) ≤ 27 * M ^ 2 * ε * R ^ 3 := by
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h] at hε
    norm_num at hε
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h := Geometry.slab_card (a := fun _ => -((M * R : ℕ) : ℤ)) (n := 2 * (M * R) + 1) (i := d)
    (by positivity) (by linarith : 0 ≤ ε * R) s
  rw [← slab_eq] at h
  refine h.trans ?_
  have h1 : 2 * (ε * R) + 1 ≤ 3 * (ε * R) := by linarith
  have h2 : ((2 * (M * R) + 1 : ℕ) : ℝ) ≤ 3 * (M * R) := by
    push_cast
    nlinarith
  calc (2 * (ε * R) + 1) * ((2 * (M * R) + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (ε * R) * (3 * (M * R)) ^ 2 := by
        gcongr
    _ = _ := by ring

theorem sum_integral_three_le (s : Finset Site) {f g h : Site → Ω → ℝ}
    (hf : ∀ x, MemLp (f x) 2 μ) (hg : ∀ x, MemLp (g x) 2 μ) (hh : ∀ x, MemLp (h x) 2 μ)
    {A₁ A₂ A₃ : ℝ} (h₁ : ∑ x ∈ s, ∫ ω, f x ω ^ 2 ∂μ ≤ A₁) (h₂ : ∑ x ∈ s, ∫ ω, g x ω ^ 2 ∂μ ≤ A₂)
    (h₃ : ∑ x ∈ s, ∫ ω, h x ω ^ 2 ∂μ ≤ A₃) :
    ∑ x ∈ s, ∫ ω, (f x ω - g x ω + h x ω) ^ 2 ∂μ ≤ 3 * (A₁ + A₂ + A₃) := by
  have key (x : Site) : ∫ ω, (f x ω - g x ω + h x ω) ^ 2 ∂μ ≤
      3 * (∫ ω, f x ω ^ 2 ∂μ + ∫ ω, g x ω ^ 2 ∂μ + ∫ ω, h x ω ^ 2 ∂μ) := by
    have i₁ := (hf x).integrable_sq
    have i₂ := (hg x).integrable_sq
    have i₃ := (hh x).integrable_sq
    have i₁₂ : Integrable (fun ω => f x ω ^ 2 + g x ω ^ 2) μ := i₁.add i₂
    rw [← integral_add i₁ i₂, ← integral_add i₁₂ i₃, ← integral_const_mul]
    refine integral_mono (((hf x).sub (hg x)).add (hh x)).integrable_sq
      ((i₁₂.add i₃).const_mul 3) fun ω => ?_
    change (f x ω - g x ω + h x ω) ^ 2 ≤ 3 * (f x ω ^ 2 + g x ω ^ 2 + h x ω ^ 2)
    nlinarith [sq_nonneg (f x ω + g x ω), sq_nonneg (f x ω - h x ω), sq_nonneg (g x ω + h x ω)]
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- The fixed random data: conductances, representatives and weights. -/
structure Frame (μ : Measure Ω) (m' m₂ : ℕ → ℝ) (b B G : ℝ) (c D : LatticeBond → Ω → ℝ)
    (π : Ω → Site → Site) : Prop where
  elliptic : Elliptic μ m' c
  nearby : Nearby μ b B π
  weighted : Weighted μ m₂ D
  nonneg : 0 ≤ G
  detoured : Detoured μ G c D π

variable [IsProbabilityMeasure μ]

theorem Frame.exists_thin_sq (h : Frame μ m' m₂ b B G c D π) (m : ℕ → ℝ) (C : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε a : ℝ, 0 < ε → ε ≤ 1 → 0 < a → a ≤ 1 → ∀ᶠ R : ℕ in atTop,
      ∀ U : Site → Ω → ℝ, Rough μ m C R U c → ∀ k : Site, (∀ i, |(k i : ℝ)| ≤ a ^ 8 * R) →
        ∀ (d : Fin 3) (s : ℝ), ∑ x ∈ slab (M * R) d s (ε * R),
          ∫ ω, (U (x + k) ω - U x ω) ^ 2 ∂μ ≤ K * ε * a * R ^ 3 := by
  obtain ⟨K, hK, hs⟩ := Smooth.exists_slab (μ := μ) (fun q => moved b B m q + m₂ q) (G * C) hM
  refine ⟨3 * (3 * K + 2), by positivity, fun ε a hε hε1 ha ha1 => ?_⟩
  have hn := exists_near_power h.elliptic h.nearby m C (27 * M ^ 2) (by positivity)
    (one_le_two) (mul_pos hε ha)
  have hR : ∀ᶠ R : ℕ in atTop, 1 ≤ ε * R := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε
    exact this.eventually_ge_atTop 1
  filter_upwards [hn, hR, eventually_ge_atTop 1] with R hn hεR hR1 U hU k hk d s
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hV := hU.smooth hR1 h.elliptic h.nearby h.weighted h.nonneg h.detoured
  have h1 := hs hV hR1 a ha.le ha1 k hk d s (ε * R) (by positivity)
  have hcard : ((slab (M * R) d s (ε * R)).card : ℝ) ≤ 27 * M ^ 2 * R ^ 3 := by
    refine (slab_card_le hM d s hεR).trans ?_
    calc 27 * (M:ℝ) ^ 2 * ε * R ^ 3 ≤ 27 * (M:ℝ) ^ 2 * 1 * R ^ 3 := by gcongr
      _ = _ := by ring
  have h2 := hn U hU _ hcard
  have h3 := hn U hU ((slab (M * R) d s (ε * R)).map (addRightEmbedding k))
    (by rwa [Finset.card_map])
  rw [Finset.sum_map] at h3
  simp only [sq_abs, addRightEmbedding_apply] at h2 h3
  have hd (x : Site) := (h.nearby.moderate_sub hU.field x).memLp_two
  have h4 := sum_integral_three_le (slab (M * R) d s (ε * R))
    (fun x => ((hV.field (x + k)).sub (hV.field x)).memLp_two) (fun x => hd (x + k)) hd h1 h3 h2
  refine (Finset.sum_congr rfl fun x _ => integral_congr_ae (.of_forall fun ω => ?_)).trans_le
    (h4.trans ?_)
  · ring
  · have h5 : K * a * (2 * (ε * R) + 1) * R ^ 2 ≤ 3 * K * (ε * a * R ^ 3) := by
      calc K * a * (2 * (ε * R) + 1) * R ^ 2 ≤ K * a * (3 * (ε * R)) * R ^ 2 := by
            gcongr
            linarith
        _ = _ := by ring
    calc 3 * (K * a * (2 * (ε * R) + 1) * R ^ 2 + ε * a * R ^ 3 + ε * a * R ^ 3) ≤
        3 * (3 * K * (ε * a * R ^ 3) + ε * a * R ^ 3 + ε * a * R ^ 3) := by gcongr
      _ = _ := by ring

/-- Every finite order. -/
theorem Frame.exists_thin_power (h : Frame μ m' m₂ b B G c D π) (m : ℕ → ℝ) (C : ℝ) (hM : 1 ≤ M)
    {q : ℕ} (hq : 1 ≤ q) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε a : ℝ, 0 < ε → ε ≤ 1 → 0 < a → a ≤ 1 →
      ∀ᶠ R : ℕ in atTop, ∀ U : Site → Ω → ℝ, Rough μ m C R U c →
        ∀ k : Site, (∀ i, |(k i : ℝ)| ≤ a ^ 8 * R) → ∀ (d : Fin 3) (s : ℝ),
          ∑ x ∈ slab (M * R) d s (ε * R), ∫ ω, |U (x + k) ω - U x ω| ^ q ∂μ ≤
            K * ε * √a * R ^ 3 := by
  obtain ⟨K, hK, hs⟩ := h.exists_thin_sq m C hM
  let T := |twice m (2 * (q - 1))|
  refine ⟨√(K * (27 * M ^ 2 * T)), by positivity, fun ε a hε hε1 ha ha1 => ?_⟩
  have hR : ∀ᶠ R : ℕ in atTop, 1 ≤ ε * R :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop 1
  filter_upwards [hs ε a hε hε1 ha ha1, hR] with R hs hεR U hU k hk d s
  have hd (x : Site) := (hU.field (x + k)).sub (hU.field x)
  have e (x : Site) (ω : Ω) : (|U (x + k) ω - U x ω| ^ (q - 1)) ^ 2 =
      |U (x + k) ω - U x ω| ^ (2 * (q - 1)) := by rw [← pow_mul, mul_comm]
  have hp (x : Site) : AEStronglyMeasurable (fun ω => |U (x + k) ω - U x ω| ^ (q - 1)) μ :=
    (hd x).measurable.norm.pow (q - 1)
  have h1 := sum_integral_mul_le (slab (M * R) d s (ε * R)) (μ := μ)
    (f := fun x ω => U (x + k) ω - U x ω) (g := fun x ω => |U (x + k) ω - U x ω| ^ (q - 1))
    (B := 27 * M ^ 2 * ε * R ^ 3 * T) (fun x _ => (hd x).memLp_two)
    (fun x _ => (memLp_two_iff_integrable_sq (hp x)).mpr
      (by simpa only [e] using (hd x).integrable (2 * (q - 1))))
    (hs U hU k hk d s) (by
      simp only [e]
      refine (Finset.sum_le_card_nsmul _ _ T fun x _ => ((hd x).le _).trans (le_abs_self _)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (slab_card_le hM d s hεR) (abs_nonneg _))
  refine (Finset.sum_congr rfl fun x _ => integral_congr_ae (.of_forall fun ω => ?_)).trans_le
    (h1.trans (sqrt_mul_sqrt_le (by positivity) (by positivity) (le_of_eq ?_)))
  · rw [abs_mul, abs_pow, abs_abs, ← pow_succ']
    congr 1
    omega
  · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ha.le]
    ring

/-- Random weights with a bounded fourth moment. -/
theorem Frame.exists_thin_weight (h : Frame μ m' m₂ b B G c D π) (m : ℕ → ℝ) (C S : ℝ)
    (hS : 0 ≤ S) (hM : 1 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε a : ℝ, 0 < ε → ε ≤ 1 → 0 < a → a ≤ 1 →
      ∀ᶠ R : ℕ in atTop, ∀ U : Site → Ω → ℝ, Rough μ m C R U c → ∀ W : Site → Ω → ℝ,
        (∀ x, MemLp (W x) 4 μ ∧ ∫ ω, W x ω ^ 4 ∂μ ≤ S) →
          ∀ k : Site, (∀ i, |(k i : ℝ)| ≤ a ^ 8 * R) → ∀ (d : Fin 3) (s : ℝ),
            ∑ x ∈ slab (M * R) d s (ε * R), ∫ ω, W x ω ^ 2 * (U (x + k) ω - U x ω) ^ 2 ∂μ ≤
              K * ε * √(√a) * R ^ 3 := by
  obtain ⟨K, hK, hs⟩ := h.exists_thin_power m C hM (q := 4) (by norm_num)
  refine ⟨√(27 * M ^ 2 * S * K), by positivity, fun ε a hε hε1 ha ha1 => ?_⟩
  have hR : ∀ᶠ R : ℕ in atTop, 1 ≤ ε * R :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop 1
  filter_upwards [hs ε a hε hε1 ha ha1, hR] with R hs hεR U hU W hW k hk d s
  have hd (x : Site) := (hU.field (x + k)).sub (hU.field x)
  have e4 (t : ℝ) : |t| ^ 4 = (t ^ 2) ^ 2 := by
    rw [← sq_abs t]
    ring
  have hW2 (x : Site) : MemLp (fun ω => W x ω ^ 2) 2 μ := by
    have hm : AEStronglyMeasurable (fun ω => W x ω ^ 2) μ := (hW x).1.aestronglyMeasurable.pow 2
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    have := (hW x).1.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, e4] using this
  have hp (x : Site) : AEStronglyMeasurable (fun ω => (U (x + k) ω - U x ω) ^ 2) μ :=
    (hd x).measurable.pow 2
  have h1 := sum_integral_mul_le (slab (M * R) d s (ε * R)) (μ := μ)
    (f := fun x ω => W x ω ^ 2) (g := fun x ω => (U (x + k) ω - U x ω) ^ 2)
    (A := 27 * M ^ 2 * ε * R ^ 3 * S) (fun x _ => hW2 x)
    (fun x _ => (memLp_two_iff_integrable_sq (hp x)).mpr
      (by simpa only [e4] using (hd x).integrable 4)) (by
      refine (Finset.sum_le_card_nsmul _ _ S fun x _ => ?_).trans ?_
      · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))) (hW x).2
        ring
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (slab_card_le hM d s hεR) hS)
    (by simpa only [e4] using hs U hU k hk d s)
  refine (Finset.sum_congr rfl fun x _ => integral_congr_ae (.of_forall fun ω => ?_)).trans_le
    (h1.trans (sqrt_mul_sqrt_le (by positivity) (by positivity) (le_of_eq ?_)))
  · exact (abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.sqrt_nonneg _)]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
