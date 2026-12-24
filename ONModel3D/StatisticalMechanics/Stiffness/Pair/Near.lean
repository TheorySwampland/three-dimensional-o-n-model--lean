module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Blend
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Coarse
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Partition
import Mathlib.Tactic.Linarith

/-! The pairing of the potential with the quadrant derivatives of a rough prediction
in a fixed macroscopic box, continuity/scalar-variance/slice.md, (1). The potential is
replaced by its finite rank approximation, each term of which has a limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover IsAligned)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (bulk sample Within FiniteRank
  ErgodicReplacement MeanLimit Partition smoothed)
open Cut (SignDecay)
open Mark (Axes)
open Walk (speed)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest →ₗ[ℝ] ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {M L : ℕ} {χ g b : RealTest}

theorem exists_test_bound {f : RealTest} (hf : HasCompactSupport (⇑f)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hf.exists_bound_of_continuous f.continuous
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩

theorem within_testMul {f : RealTest} (h : Within M χ) : Within M (testMul χ f) := fun x hx => by
  rw [testMul_apply, h x hx, zero_mul]

/-- A trace of the finite rank approximation is close to the trace of the function. -/
theorem exists_fine (hT : IsTrace ℓ) (hb : HasCompactSupport (⇑b)) (hχ : Within M χ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, κ ≤ κ₀ → ∀ (n : ℕ) (h ψ : Fin n → RealTest), Partition κ M h ψ →
      |ℓ (testMul χ b) - ∑ j, (∫ y, ψ j y * b y) * ℓ (testMul χ (h j))| ≤ δ := by
  obtain ⟨c, hc⟩ := hT M
  obtain ⟨a, ha, ha'⟩ := exists_test_bound (compact_of_within hχ)
  let δ' := δ / (|c| * a + 1)
  have hd : 0 < |c| * a + 1 := by positivity
  have hδ' : 0 < δ' := div_pos hδ hd
  obtain ⟨κ₁, hκ₁, hu⟩ := Metric.uniformContinuous_iff.mp
    (hb.uniformContinuous_of_continuous b.continuous) δ' hδ'
  refine ⟨κ₁ / 2, half_pos hκ₁, fun κ hκ n h ψ hP => ?_⟩
  let f : RealTest := testMul χ b - ∑ j, (∫ y, ψ j y * b y) • testMul χ (h j)
  have h1 : ℓ f = ℓ (testMul χ b) - ∑ j, (∫ y, ψ j y * b y) * ℓ (testMul χ (h j)) := by
    simp only [f, map_sub, map_sum, map_smul, smul_eq_mul]
  have h2 (x : QFTInfra.Foundation.Point 2) : f x = χ x * (b x - ∑ j, h j x * ∫ y, ψ j y * b y) := by
    simp only [f, sub_apply, sum_apply, smul_apply, testMul_apply,
      smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 (x : QFTInfra.Foundation.Point 2) : |f x| ≤ a * δ' := by
    rw [h2, abs_mul]
    by_cases hx : ∃ i, (M:ℝ) < |(x i : ℝ)|
    · rw [hχ x hx, abs_zero, zero_mul]
      positivity
    · push Not at hx
      refine mul_le_mul (ha' x) ?_ (abs_nonneg _) ha
      refine hP.approximate b.continuous (fun x y _ hxy => ?_) hx
      have h4 : dist x y < κ₁ := by
        refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ κ₁ / 2)).mpr fun i => ?_)
          (half_lt_self hκ₁)
        exact (hxy i).trans hκ
      exact (hu h4).le
  have h5 : Within M f := fun x hx => by rw [h2, hχ x hx, zero_mul]
  rw [← h1]
  refine (hc f _ h5 h3).trans ?_
  calc c * (a * δ') ≤ |c| * (a * δ') := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ = (|c| * a) * δ' := by ring
    _ ≤ (|c| * a + 1) * δ' := mul_le_mul_of_nonneg_right (by linarith) hδ'.le
    _ = δ := mul_div_cancel₀ _ hd.ne'

/-- The pairing in a fixed macroscopic box. -/
theorem Cuts.near (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 < β) (hν : IsPhase β ν)
    (ha : IsAligned E ν) (hs : SignDecay β E ν) (hm : Compact.Moments β E ν)
    (he : ErgodicReplacement β E ν) (hl : MeanLimit β E ν A) (hr : FiniteRank β E ν)
    (hT : IsTrace ℓ) (hg : ∀ x, |g x| ≤ 1) (hgL : Within L g) (hb : HasCompactSupport (⇑b))
    (hbg : ∀ f : RealTest, HasCompactSupport (⇑f) → newtonPair f g = ∫ x, f x * b x)
    (hχ : Within M χ) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R : ℕ in atTop,
      (∀ x ∈ box (M * R), Integrable (fun η => sample R χ x * (speed β E x η *
        bulk β E R (box (L * R)) (sample R g) x η) * D ε R x η) (shade E ν).toMeasure) ∧
      |act E ν R (box (M * R)) (fun x η => sample R χ x * (speed β E x η *
        bulk β E R (box (L * R)) (sample R g) x η)) (D ε R) -
          A / ⟪E.p, magnetization ν⟫_ℝ * ℓ (testMul χ b)| ≤ θ := by
  let q := A / ⟪E.p, magnetization ν⟫_ℝ
  obtain ⟨C₂, hC₂, hco⟩ := hc.coarse_le hβ.le hν.stationary hr hg M χ
  obtain ⟨κ₀, hκ₀, hfine⟩ := exists_fine (M := M) (χ := χ) hT hb hχ
    (show 0 < θ / (4 * (|q| + 1)) by positivity)
  obtain ⟨κ, ⟨hκ, hκ1, hκ2⟩, hκ3⟩ : ∃ κ : ℝ, (0 < κ ∧ κ ≤ 1 ∧ κ ≤ κ₀) ∧
      C₂ * κ ^ (1/64 : ℝ) ≤ θ / 4 := by
    have h1 : Tendsto (fun κ : ℝ => C₂ * κ ^ (1/64 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ((Real.continuousAt_rpow_const 0 (1/64) (.inr (by norm_num))).tendsto.const_mul C₂)
      rw [Real.zero_rpow (by norm_num), mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ κ₀ := by
      filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < min 1 κ₀ by positivity)] with κ hκ
      exact ⟨hκ.1, hκ.2.trans (min_le_left _ _), hκ.2.trans (min_le_right _ _)⟩
    exact (h3.and (h1.eventually (ge_mem_nhds (by positivity)))).exists
  obtain ⟨n, h, ψ, hP⟩ := Compact.exists_partition hκ hκ1 M
  let c := 8 / κ ^ 3
  have hc0 : 0 < c := by positivity
  let ψ' (j : Fin n) : RealTest := c⁻¹ • ψ j
  let f (j : Fin n) : RealTest := c • testMul χ (h j)
  have hψ' (j : Fin n) (x) : |ψ' j x| ≤ 1 := by
    change |c⁻¹ * ψ j x| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc0), abs_of_nonneg (hP.nonneg_density j x),
      inv_mul_le_iff₀ hc0, mul_one]
    exact hP.density_le j x
  have hψM (j : Fin n) : Within (M + 1) (ψ' j) := fun x hx => by
    change c⁻¹ * ψ j x = 0
    rw [hP.within_density j x hx, mul_zero]
  have hfM (j : Fin n) : Within M (f j) := fun x hx => by
    change c * testMul χ (h j) x = 0
    rw [within_testMul hχ x hx, mul_zero]
  choose C' hC' hsm using fun j => hc.smooth (h := f j) (ψ := ψ' j) (g := g) hβ hν ha hs hm he hl
    (hfM j) (hψ' j) (hψM j) hg hgL
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∑ j, C' j) * ε ^ (1/8 : ℝ) ≤ θ / 8 := by
    have h2 := ((Real.continuousAt_rpow_const 0 (1/8) (.inr (by norm_num))).tendsto.const_mul
      (∑ j, C' j))
    rw [Real.zero_rpow (by norm_num), mul_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by positivity))
  filter_upwards [hlim, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with ε h1 hε
  have hθn : 0 < θ / (8 * (n + 1)) := by positivity
  filter_upwards [hco κ hκ hκ1 n h ψ hP ε hε (θ / 8) (by positivity),
    eventually_all.mpr fun j => hsm j ε hε _ hθn] with R h2 h3
  let u (x : Site) (η : SpinConfiguration N) := bulk β E R (box (L * R)) (sample R g) x η
  let t (j : Fin n) (x : Site) (η : SpinConfiguration N) := sample R (f j) x * (speed β E x η *
    Compact.average (M + 1) R (ψ' j) fun y => u y η)
  have havg (j : Fin n) (η : SpinConfiguration N) : Compact.average (M + 1) R (ψ j) (fun y => u y η) =
      c * Compact.average (M + 1) R (ψ' j) fun y => u y η := by
    have h4 (x : Site) : sample R (ψ' j) x = c⁻¹ * sample R (ψ j) x := rfl
    simp only [Compact.average, h4, mul_assoc, ← Finset.mul_sum]
    rw [mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  have hdec (x : Site) (η : SpinConfiguration N) : sample R χ x * (speed β E x η * u x η) =
      coarse β E M L R h ψ χ g x η + ∑ j, t j x η := by
    have h4 (j : Fin n) : sample R (f j) x = c * (sample R χ x * sample R (h j) x) :=
      congrArg (c * ·) (testMul_apply χ (h j) _)
    have h5 : ∑ j, t j x η = sample R χ x * (speed β E x η *
        smoothed M R h ψ (fun y => u y η) x) := by
      simp only [t, h4, smoothed, havg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h5, coarse]
    ring
  have hti (j : Fin n) (x : Site) (hx : x ∈ box (M * R)) : Integrable (fun η => t j x η * D ε R x η)
      (shade E ν).toMeasure := (h3 j).1 x hx
  have hsum (x : Site) (hx : x ∈ box (M * R)) : Integrable (fun η => (∑ j, t j x η) * D ε R x η)
      (shade E ν).toMeasure := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => hti j x hx
  have hact : act E ν R (box (M * R)) (fun x η => sample R χ x * (speed β E x η * u x η)) (D ε R) =
      act E ν R (box (M * R)) (coarse β E M L R h ψ χ g) (D ε R) +
        ∑ j, act E ν R (box (M * R)) (t j) (D ε R) := by
    rw [act_congr fun x _ η => hdec x η, act_add h2.1 hsum, act_sum _ fun j _ => hti j]
  refine ⟨fun x hx => ?_, ?_⟩
  · have h4 := (h2.1 x hx).add (hsum x hx)
    refine h4.congr (ae_of_all _ fun η => ?_)
    simp only [Pi.add_apply]
    rw [← add_mul, ← hdec]
  let I (j : Fin n) := ∫ y, ψ j y * b y
  have hval (j : Fin n) : ℓ (f j) * (q * newtonPair (ψ' j) g) = q * (I j * ℓ (testMul χ (h j))) := by
    have h4 : newtonPair (ψ' j) g = c⁻¹ * I j := by
      rw [hbg _ (compact_of_within (hψM j)), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change c⁻¹ * ψ j y * b y = c⁻¹ * (ψ j y * b y)
      ring
    rw [h4]
    change ℓ (c • testMul χ (h j)) * _ = _
    rw [map_smul, smul_eq_mul]
    field_simp
  have h5 : |∑ j, act E ν R (box (M * R)) (t j) (D ε R) - q * ∑ j, I j * ℓ (testMul χ (h j))| ≤
      θ / 4 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun j => C' j * ε ^ (1/8 : ℝ) + θ / (8 * (n + 1))) fun j _ => by
      rw [← hval j]
      exact (h3 j).2).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h6 : (n:ℝ) * (θ / (8 * (n + 1))) ≤ θ / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h6 : |q * ∑ j, I j * ℓ (testMul χ (h j)) - q * ℓ (testMul χ b)| ≤ θ / 4 := by
    rw [← mul_sub, abs_mul, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (hfine κ hκ2 n h ψ hP) (abs_nonneg q)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg q]
  have h7 := h2.2
  rw [hact]
  have t1 := abs_le.mp h5
  have t2 := abs_le.mp h6
  have t3 := abs_le.mp h7
  exact abs_le.mpr ⟨by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2],
    by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
