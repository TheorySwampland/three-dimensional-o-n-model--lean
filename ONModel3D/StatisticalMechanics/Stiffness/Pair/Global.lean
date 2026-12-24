module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Local
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Quiet
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Source
import Mathlib.Tactic.Linarith

/-! The transport identity makes the pairing of the balanced potential over the whole
lattice small. With the tail bound its part in a macroscopic box is small as well,
continuity/stiffness.md, (5) and the conclusion of section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover quench Disintegrates)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (sample Within)
open Cut (extent inset rough IsMixture)
open Mark (Axes)
open Strip (balancedShort HasBalance)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {n L : ℕ} {c d₀ : ℝ} {g : RealTest}

/-- A cutoff which is one on the cube of radius r. -/
structure IsCutoff (M : ℕ) (r : ℝ) (χ : RealTest) : Prop where
  within : Within M χ
  mem : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1
  one : ∀ x, (∀ i, |x i| ≤ r) → χ x = 1

theorem IsCutoff.far {M : ℕ} {r : ℝ} {χ : RealTest} (h : IsCutoff M r χ) {R : ℕ} (hR : 1 ≤ R) {x : Site}
    (hx : sample R χ x ≠ 1) : r * R ≤ dist x 0 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  by_contra hn
  push Not at hn
  refine hx (h.one _ fun i => ?_)
  rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
  have := dist_le_pi_dist x 0 i
  rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero] at this
  exact this.trans hn.le

/-- A bound of all large finite sums is a bound of the sum of the series. -/
theorem abs_tsum_sub_le {f : Site → ℝ} (hf : Summable f) (Z₀ : Finset Site) {a τ : ℝ}
    (h : ∀ Z, Z₀ ⊆ Z → |∑ x ∈ Z, f x - a| ≤ τ) : |∑' x, f x - a| ≤ τ :=
  le_of_tendsto ((hf.hasSum.sub_const a).abs) ((eventually_ge_atTop Z₀).mono h)

/-- The pairing of the balanced potential in a macroscopic box is small. -/
theorem Cuts.global_le (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hgb : IsGibbsState β ν) (hd : Disintegrates β 0 E ν) (hb : HasBalance β E ν n c d₀ L)
    (hm : ∀ R x, Measurable (balancedShort β E n c d₀ L R (sample R g) x))
    (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    (hFc : ∀ᶠ R in atTop, Continuous (F R)) (hl : ∀ᶠ R in atTop, DependsOn (F R) {x | x 0 < 0})
    (hF : ∃ k, ∀ᶠ R in atTop, ∫ σ, F R σ ^ 6 ∂ν.toMeasure ≤ k) (hg : ∀ x, |g x| ≤ 1)
    (hgL : Within L g) (hg0 : ∫ x, g x = 0) {C₃ : ℝ}
    (hsrc : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ θ : ℝ, 0 < θ → ∀ᶠ R : ℕ in atTop,
      |∫ σ, quench β 0 E (rough β ν (extent R) (w ε R) (F R)) σ * tally E L R g σ ∂ν.toMeasure| ≤
        C₃ * √ε + θ) : ∃ C₄ δ l₀ : ℝ, 0 ≤ C₄ ∧ 0 < δ ∧ 1 ≤ l₀ ∧
      ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ r : ℝ, l₀ ≤ r → ∀ (M : ℕ) (χ : RealTest), IsCutoff M r χ →
        ∀ θ : ℝ, 0 < θ → ∀ᶠ R : ℕ in atTop,
          |act E ν R (box (M * R)) (fun x η => sample R χ x * stream β E n c d₀ L R g x η) (D ε R)| ≤
            C₄ * r ^ (-δ) + C₃ * √ε + θ := by
  classical
  obtain ⟨C₄, δ, l₀, hC₄, hδ, hl₀, htail⟩ := hc.tail_le hβ ht hb hg
  obtain ⟨k, hk⟩ := hF
  obtain ⟨e, he, htrans⟩ := hb.transport g hgL hg hg0
  refine ⟨C₄, δ, l₀, hC₄, hδ, hl₀, fun ε hε r hr M χ hχ θ hθ => ?_⟩
  let B := max k 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hθ4 : 0 < θ / 4 := by positivity
  have he' : ∀ᶠ R in atTop, e R * B ≤ θ / 4 := by
    have h1 := he.mul_const B
    rw [zero_mul] at h1
    exact h1.eventually (ge_mem_nhds hθ4)
  filter_upwards [htail ε hε r hr (θ / 4) hθ4, hc.short_le ht hb hm hg hε hθ4, hsrc ε hε _ hθ4, he',
    htrans, hw ε hε, hFc, hl, hk, (hc.budget ε hε).gradient, eventually_ge_atTop 1,
    isFlux_of_budget hc.weight hc.nonneg hε.1 (hc.budget ε hε)] with
    R h1 h2 h3 h4 h5 e1 e2 e3 e4 e5 hR h6
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let ρ := (R:ℝ) ^ (1/2 : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hR0 _
  let H := rough β ν (extent R) (w ε R) (F R)
  let G := quench β 0 E H
  let u := stream β E n c d₀ L R g
  let v (x : Site) := balancedShort β E n c d₀ L R (sample R g) x
  obtain ⟨hHc, hH6⟩ := rough_pow hgb e2 e3 e1 (by decide : Even 6)
  obtain ⟨bH, hbH⟩ := Color.exists_bound hHc
  have hGm : Measurable G := Color.measurable_quench hβ 0 E hHc
  have hGb := Color.abs_quench_le β 0 E hbH
  have hG6 : ∫ η, G η ^ 6 ∂(shade E ν).toMeasure ≤ B ^ 6 := by
    rw [Color.integral_shade E ν (G := fun η => G η ^ 6) (hGm.pow_const 6).aestronglyMeasurable]
    have h7 (σ : SpinConfiguration N) : G (cover E σ) = G σ := Color.quench_cover β 0 E H σ
    simp only [h7]
    refine (integral_quench_pow hβ hd hHc (by decide : Even 6)).trans (hH6.trans (e4.trans ?_))
    exact (le_max_left k 1).trans (le_self_pow₀ hB1 (by norm_num))
  obtain ⟨hsum, hid⟩ := h5 G (D ε R) B e5 (zero_le_one.trans hB1)
    (MemLp.of_bound hGm.aestronglyMeasurable bH (ae_of_all _ hGb)) hG6
  have hT : ∫ σ, G (cover E σ) * ((∑ y ∈ box (L * R), sample R g y * ⟪E.q - E.p, (σ y).val⟫_ℝ) /
      (R:ℝ) ^ (5/2 : ℝ)) ∂ν.toMeasure = ∫ σ, quench β 0 E H σ * tally E L R g σ ∂ν.toMeasure := by
    have h7 (σ : SpinConfiguration N) : G (cover E σ) = G σ := Color.quench_cover β 0 E H σ
    simp only [h7]
    rfl
  rw [hT] at hid
  let f (x : Site) := ∫ η, (u x η + v x η) * D ε R x η ∂(shade E ν).toMeasure
  let S := act E ν R (box (M * R)) (fun x η => sample R χ x * u x η) (D ε R)
  have hum (x : Site) : Measurable (u x) := measurable_stream hβ hb R x
  obtain ⟨b, hbb⟩ := hb.bounded R (sample R g)
  have hub (x : Site) (η : SpinConfiguration N) : |u x η| ≤ b := (abs_stream_le hβ R x η).trans (hbb x η)
  have iu (x : Site) : Integrable (fun η => u x η * D ε R x η) (shade E ν).toMeasure :=
    h6.integrable hc.weight ht x (hum x) (hub x)
  have iv (x : Site) : Integrable (fun η => v x η * D ε R x η) (shade E ν).toMeasure :=
    (h2 {x}).1 x (Finset.mem_singleton_self x)
  let I (x : Site) := ∫ η, u x η * D ε R x η ∂(shade E ν).toMeasure
  let I' (x : Site) := ∫ η, v x η * D ε R x η ∂(shade E ν).toMeasure
  have hf (x : Site) : f x = sample R χ x * I x + (1 - sample R χ x) * I x + I' x := by
    have h7 : f x = I x + I' x := by
      simp only [f, I, I', add_mul]
      exact integral_add (iu x) (iv x)
    rw [h7]
    ring
  have hS : S * ρ = ∑ x ∈ box (M * R), sample R χ x * I x := by
    simp only [S, act]
    rw [div_mul_cancel₀ _ hρ.ne']
    simp only [mul_assoc, integral_const_mul]
    rfl
  have hZ (Z : Finset Site) (hZ : box (M * R) ⊆ Z) :
      |∑ x ∈ Z, f x - S * ρ| ≤ (C₄ * r ^ (-δ) + θ / 4) * ρ + θ / 4 * ρ := by
    have h7 : ∑ x ∈ Z, sample R χ x * I x = S * ρ := by
      rw [hS]
      refine (Finset.sum_subset hZ fun x _ hx => ?_).symm
      rw [Compact.sample_zero hχ.within hR hx, zero_mul]
    simp only [hf, Finset.sum_add_distrib]
    rw [h7, add_assoc, add_sub_cancel_left]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · let Z' := Z.filter fun x => sample R χ x ≠ 1
      have h8 : ∑ x ∈ Z, (1 - sample R χ x) * I x = ∑ x ∈ Z', (1 - sample R χ x) * I x := by
        refine (Finset.sum_filter_of_ne (p := fun x => sample R χ x ≠ 1) fun x _ hx h9 => hx ?_).symm
        rw [h9, sub_self, zero_mul]
      rw [h8]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans
        (h1 Z' fun x hx => hχ.far hR (Finset.mem_filter.mp hx).2))
      rw [abs_mul]
      have h9 := hχ.mem fun i => (x i : ℝ) / R
      have h10 : |1 - sample R χ x| ≤ 1 := abs_le.mpr
        ⟨by linarith [h9.2, show sample R χ x = χ fun i => (x i : ℝ) / R from rfl],
          by linarith [h9.1, show sample R χ x = χ fun i => (x i : ℝ) / R from rfl]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) h10).trans abs_integral_le_integral_abs
    · exact ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => abs_integral_le_integral_abs)).trans (h2 Z).2
  have hlim := abs_tsum_sub_le hsum (box (M * R)) hZ
  have hsqrt : √(R:ℝ) = ρ := Real.sqrt_eq_rpow _
  rw [hsqrt] at hid
  have hid' : |(∑' x, f x) / ρ - ∫ σ, quench β 0 E H σ * tally E L R g σ ∂ν.toMeasure| ≤ e R * B := hid
  have h7 : |(∑' x, f x) / ρ| ≤ C₃ * √ε + θ / 4 + θ / 4 := by
    have a1 := abs_le.mp (hid'.trans h4)
    have a2 : -(C₃ * √ε + θ / 4) ≤ ∫ σ, quench β 0 E H σ * tally E L R g σ ∂ν.toMeasure ∧
      ∫ σ, quench β 0 E H σ * tally E L R g σ ∂ν.toMeasure ≤ C₃ * √ε + θ / 4 := abs_le.mp h3
    exact abs_le.mpr ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  have h8 : |(∑' x, f x) / ρ - S| ≤ C₄ * r ^ (-δ) + θ / 4 + θ / 4 := by
    have h9 : (∑' x, f x) / ρ - S = (∑' x, f x - S * ρ) / ρ := by
      rw [sub_div, mul_div_cancel_right₀ _ hρ.ne']
    rw [h9, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    exact hlim.trans_eq (by ring)
  have a1 := abs_le.mp h7
  have a2 := abs_le.mp h8
  change |S| ≤ _
  exact abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
