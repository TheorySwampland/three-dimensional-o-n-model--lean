module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Tail
import Mathlib.Tactic.Linarith

/-! In a fixed macroscopic box the balanced potential may be replaced by the
potential itself in the pairing with the quadrant derivatives, continuity/stiffness.md,
section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (bulk sample Within)
open Mark (Axes)
open Strip (balanced HasBalance)
open Walk (speed)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {n L : ℕ} {c d₀ : ℝ} {g χ : RealTest}

theorem sum_sqrt_le (s : Finset Site) {a : Site → ℝ} (ha : ∀ x ∈ s, 0 ≤ a x) :
    ∑ x ∈ s, √(a x) ≤ √s.card * √(∑ x ∈ s, a x) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => 1) fun x => √(a x)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rwa [Finset.sum_congr rfl fun x hx => Real.sq_sqrt (ha x hx)] at h

/-- The balanced potential and the potential have the same local pairing. -/
theorem Cuts.replace (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hb : HasBalance β E ν n c d₀ L) (hg : ∀ x, |g x| ≤ 1) (hgL : Within L g) (hg0 : ∫ x, g x = 0)
    (M : ℕ) (χ : RealTest) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/4)) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ R : ℕ in atTop,
      (∀ x, Integrable (fun η => sample R χ x * stream β E n c d₀ L R g x η * D ε R x η)
        (shade E ν).toMeasure) ∧
      |act E ν R (box (M * R)) (fun x η => sample R χ x * stream β E n c d₀ L R g x η) (D ε R) -
        act E ν R (box (M * R)) (fun x η => sample R χ x * (speed β E x η *
          bulk β E R (box (L * R)) (sample R g) x η)) (D ε R)| ≤ θ := by
  obtain ⟨a, ha, ha'⟩ := Compact.exists_sample_le χ
  let κ := ∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure
  let s (R : ℕ) := (∑ x ∈ box (M * R), ∫ η, |balanced β E n c d₀ L R (sample R g) x η -
    bulk β E R (box (L * R)) (sample R g) x η| ^ 4 ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3
  let q (t : ℝ) := √(C / ε * (√κ * (√((2 * M + 1) ^ 3) * √(a ^ 4 * t))))
  have hq : Tendsto (fun R => q (s R)) atTop (𝓝 0) := by
    have h1 : Continuous q := by fun_prop
    have h2 : q 0 = 0 := by simp [q]
    rw [← h2]
    exact (h1.tendsto 0).comp (hb.close g hgL hg hg0 M 4 (by norm_num))
  filter_upwards [hq.eventually (ge_mem_nhds hθ), eventually_ge_atTop 1,
    isFlux_of_budget hc.weight hc.nonneg hε.1 (hc.budget ε hε)] with R h1 hR h2
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let d (x : Site) (η : SpinConfiguration N) := balanced β E n c d₀ L R (sample R g) x η -
    bulk β E R (box (L * R)) (sample R g) x η
  have hdm (x : Site) : Measurable (d x) := (hb.measurable R _ x).sub (Strip.measurable_bulk hβ E R _ _ x)
  obtain ⟨b₁, hb₁⟩ := hb.bounded R (sample R g)
  obtain ⟨b₂, hb₂⟩ : ∃ b, ∀ x (η : SpinConfiguration N), |bulk β E R (box (L * R)) (sample R g) x η| ≤ b :=
    ⟨_, fun x η => Strip.abs_bulk_le hβ E R _ _ x η⟩
  have hdb (x : Site) (η : SpinConfiguration N) : |d x η| ≤ b₁ + b₂ :=
    (abs_sub _ _).trans (add_le_add (hb₁ x η) (hb₂ x η))
  have hsp (x : Site) := Walk.measurable_speed hβ E x
  have hfac (x : Site) {f : SpinConfiguration N → ℝ} (η : SpinConfiguration N) :
      |sample R χ x * (speed β E x η * f η)| ≤ a * |f η| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (ha' R x) (mul_le_of_le_one_left (abs_nonneg _) (abs_speed hβ E x η))
      (by positivity) ha
  let u (x : Site) (η : SpinConfiguration N) := sample R χ x * (speed β E x η * d x η)
  have hum (x : Site) : Measurable (u x) := ((hsp x).mul (hdm x)).const_mul _
  have hub (x : Site) (η : SpinConfiguration N) : |u x η| ≤ a * (b₁ + b₂) :=
    (hfac x η).trans (mul_le_mul_of_nonneg_left (hdb x η) ha)
  have hu4 (x : Site) : MemLp (u x) 4 (shade E ν).toMeasure :=
    MemLp.of_bound (hum x).aestronglyMeasurable _ (ae_of_all _ (hub x))
  have hle (x : Site) : ∫ η, u x η ^ 4 ∂(shade E ν).toMeasure ≤
      a ^ 4 * ∫ η, |d x η| ^ 4 ∂(shade E ν).toMeasure := by
    rw [← integral_const_mul]
    have hi : Integrable (fun η => |d x η| ^ 4) (shade E ν).toMeasure := by
      refine (integrable_const ((b₁ + b₂) ^ 4)).mono' ((hdm x).abs.pow_const 4).aestronglyMeasurable
        (ae_of_all _ fun η => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdb x η) 4
    refine integral_mono_of_nonneg (ae_of_all _ fun η => by positivity) (hi.const_mul _)
      (ae_of_all _ fun η => ?_)
    simp only
    rw [← (by decide : Even 4).pow_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfac x η) 4
  have hsum : ∑ x ∈ box (M * R), ∫ η, (K x η * u x η) ^ 2 ∂(shade E ν).toMeasure ≤
      √κ * (√((2 * M + 1) ^ 3) * √(a ^ 4 * s R)) * (R:ℝ) ^ 3 := by
    refine (Finset.sum_le_sum fun x _ => (weight_fourth hc.weight ht x (hu4 x)).2).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (sum_sqrt_le _ fun x _ => integral_nonneg fun η => by positivity).trans ?_
    have h3 : ∑ x ∈ box (M * R), ∫ η, u x η ^ 4 ∂(shade E ν).toMeasure ≤ a ^ 4 * s R * (R:ℝ) ^ 3 := by
      refine (Finset.sum_le_sum fun x _ => hle x).trans_eq ?_
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      simp only [s]
      rw [div_mul_cancel₀ _ (by positivity)]
    refine (mul_le_mul (Real.sqrt_le_sqrt (Cut.card_macro_le M hR)) (Real.sqrt_le_sqrt h3)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul' _ (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 3)]
    have h4 : √((R:ℝ) ^ 3) * √((R:ℝ) ^ 3) = (R:ℝ) ^ 3 := Real.mul_self_sqrt (by positivity)
    calc _ = √((2 * M + 1) ^ 3) * √(a ^ 4 * s R) * (√((R:ℝ) ^ 3) * √((R:ℝ) ^ 3)) := by ring
      _ = _ := by rw [h4]
  have h3 := h2.act_le (Z := box (M * R)) (u := u) hc.weight (div_nonneg hc.nonneg hε.1.le) hR
    (by positivity) (fun x _ => (weight_fourth hc.weight ht x (hu4 x)).1) hsum
  have i1 (x : Site) : Integrable (fun η => sample R χ x * stream β E n c d₀ L R g x η * D ε R x η)
      (shade E ν).toMeasure :=
    h2.integrable hc.weight ht x ((measurable_stream hβ hb R x).const_mul _) fun η =>
      (hfac x η).trans (mul_le_mul_of_nonneg_left (hb₁ x η) ha)
  have i2 (x : Site) : Integrable (fun η => sample R χ x * (speed β E x η *
      bulk β E R (box (L * R)) (sample R g) x η) * D ε R x η) (shade E ν).toMeasure :=
    h2.integrable hc.weight ht x (((hsp x).mul (Strip.measurable_bulk hβ E R _ _ x)).const_mul _)
      fun η => (hfac x η).trans (mul_le_mul_of_nonneg_left (hb₂ x η) ha)
  refine ⟨i1, ?_⟩
  have h4 : act E ν R (box (M * R)) (fun x η => sample R χ x * stream β E n c d₀ L R g x η) (D ε R) =
      act E ν R (box (M * R)) u (D ε R) + act E ν R (box (M * R)) (fun x η => sample R χ x *
        (speed β E x η * bulk β E R (box (L * R)) (sample R g) x η)) (D ε R) := by
    rw [← act_add h3.1 fun x _ => i2 x]
    refine act_congr fun x _ η => ?_
    simp only [u, d, stream]
    ring
  rw [h4, add_sub_cancel_right]
  exact h3.2.trans h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
