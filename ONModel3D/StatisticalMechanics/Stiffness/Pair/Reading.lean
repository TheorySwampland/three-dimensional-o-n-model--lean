module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Short
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Rank
import Mathlib.Tactic.Linarith

/-! The pairing of a smooth average with a smooth source is a reading of the
environment which is insensitive to single spins. It is close to the average of the
potential times the mean height, and its mean converges to the Newton pairing,
continuity/scalar-variance/slice.md, (6) and (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (cover IsAligned)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Moderate lift bulk sample
  averaged average_moderate Source Within ErgodicReplacement MeanLimit)
open Cut (SignDecay)
open Decouple (pairing IsInsensitive)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {M L : ℕ} {ψ g : RealTest}

/-- The pairing of two smooth sources at all scales. -/
def probe (β : ℝ) (E : Axes N) (M L : ℕ) (ψ g : RealTest) (R : ℕ) : SpinConfiguration N → ℝ :=
  pairing β E R (box (M * R)) (box (L * R)) (sample R ψ) (sample R g)

theorem source_sample {L' R : ℕ} (hL : L ≤ L') (hg : ∀ x, |g x| ≤ 1) :
    Source L' R (box (L * R)) (sample R g) :=
  ⟨Compact.box_mono (Nat.mul_le_mul_right R hL), fun _ => hg _⟩

theorem probe_cover (R : ℕ) (σ : SpinConfiguration N) :
    probe β E M L ψ g R (cover E σ) = probe β E M L ψ g R σ := by
  simp only [probe, pairing, Color.amplitude_p_cover]

/-- The probe is insensitive to a single spin. -/
theorem isInsensitive_probe (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hψ : ∀ x, |ψ x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) : IsInsensitive E ν (probe β E M L ψ g) :=
  Decouple.isInsensitive_pairing (L := max M L) hβ hν ha
    (fun _ _ => source_sample (le_max_left M L) hψ) fun _ _ => source_sample (le_max_right M L) hg

/-- The probe is the average of the potential times the mean height, in every moment. -/
theorem probe_near (hβ : 0 < β) (hν : IsPhase β ν) (hs : SignDecay β E ν)
    (hm : Compact.Moments β E ν) (he : ErgodicReplacement β E ν)
    (hψ : ∀ x, |ψ x| ≤ 1) (hψM : Within M ψ) (hg : ∀ x, |g x| ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun R : ℕ => ∫ σ, |probe β E M L ψ g R σ - ⟪E.p, magnetization ν⟫_ℝ *
      Compact.average M R ψ (fun x => bulk β E R (box (L * R)) (sample R g) x σ)| ^ q ∂ν.toMeasure)
        atTop (𝓝 0) := by
  obtain ⟨m, hm'⟩ := Shell.exists_moderate hm L
  obtain ⟨m₁, h₁⟩ := exists_gap (E := E) hβ.le hν.stationary hs
  let a := ⟪E.p, magnetization ν⟫_ℝ
  let u (R : ℕ) (x : Site) (σ : SpinConfiguration N) := bulk β E R (box (L * R)) (sample R g) x σ
  let U (R : ℕ) (σ : SpinConfiguration N) := Compact.average M R ψ (fun x => lift β E x σ * u R x σ) -
    a * Compact.average M R ψ (fun x => u R x σ)
  let G (R : ℕ) (σ : SpinConfiguration N) :=
    Compact.average M R ψ fun x => gap β E (box (L * R)) (sample R g) x σ
  have hsrc (R : ℕ) : Source L R (box (L * R)) (sample R g) := source_sample le_rfl hg
  have hψ' (R : ℕ) (x : Site) : |sample R ψ x| ≤ 1 := hψ _
  have hU (R : ℕ) (hR : 1 ≤ R) (q : ℕ) : Integrable (fun σ => |U R σ| ^ q) ν.toMeasure := by
    have h1 := average_moderate (M := M) zero_le_one (hψ' R) hR (U := u R) fun x => hm' R hR _ _ (hsrc R) x
    have h2 := average_moderate (M := M) zero_le_one (hψ' R) hR (U := fun x σ => lift β E x σ * u R x σ)
      fun x => (hm' R hR _ _ (hsrc R) x).of_le
        ((Strip.measurable_height' hβ.le E.p x).mul
          (Strip.measurable_bulk hβ.le E R _ _ x)).aestronglyMeasurable (ae_of_all _ fun σ => by
            have h3 := Strip.height_mem hβ.le E σ x
            rw [abs_mul]
            refine mul_le_of_le_one_left (abs_nonneg _) ?_
            exact (abs_of_nonneg h3.1).trans_le h3.2)
    have h4 : Moderate ν.toMeasure (fun q => |a| ^ q) fun _ : SpinConfiguration N => a :=
      Moderate.of_bound aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl)
    exact (h2.sub (h4.mul h1)).integrable q
  have hG (R : ℕ) (hR : 1 ≤ R) := average_moderate (M := M) zero_le_one (hψ' R) hR
    (U := fun x σ => gap β E (box (L * R)) (sample R g) x σ) fun x => h₁ _ _ (fun y => hg _) x
  have h2 : Tendsto (fun R : ℕ => (2:ℝ) ^ q * (∫ σ, |U R σ| ^ q ∂ν.toMeasure +
      averaged M 1 m₁ q * (((R:ℝ) ^ 2)⁻¹) ^ q)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun R : ℕ => ∫ σ, |U R σ| ^ q ∂ν.toMeasure) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [he L M q hq ψ hψM (η / 2) (by positivity)] with R hR
      have h4 : 0 ≤ ∫ σ, |U R σ| ^ q ∂ν.toMeasure := integral_nonneg fun σ => by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h4]
      exact (hR _ _ (hsrc R)).trans_lt (by linarith)
    have h5 : Tendsto (fun R : ℕ => (((R:ℝ) ^ 2)⁻¹) ^ q) atTop (𝓝 0) := by
      have h6 : Tendsto (fun R : ℕ => ((R:ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      simpa [zero_pow (by omega : q ≠ 0)] using h6.pow q
    simpa using (h3.add (h5.const_mul (averaged M 1 m₁ q))).const_mul ((2:ℝ) ^ q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun R => integral_nonneg fun σ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hGi := ((hG R hR).integrable q).mul_const ((((R:ℝ) ^ 2)⁻¹) ^ q)
  have key (σ : SpinConfiguration N) : |probe β E M L ψ g R σ - a *
      Compact.average M R ψ (fun x => u R x σ)| ^ q ≤
        2 ^ q * (|U R σ| ^ q + |G R σ| ^ q * (((R:ℝ) ^ 2)⁻¹) ^ q) := by
    have h3 : probe β E M L ψ g R σ - a * Compact.average M R ψ (fun x => u R x σ) =
        U R σ + G R σ * ((R:ℝ) ^ 2)⁻¹ := by
      rw [probe, pairing_eq hβ.le hR]
      simp only [U, G, u, div_eq_mul_inv]
      ring
    have h4 : |G R σ * ((R:ℝ) ^ 2)⁻¹| ^ q = |G R σ| ^ q * (((R:ℝ) ^ 2)⁻¹) ^ q := by
      rw [abs_mul, mul_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((R:ℝ) ^ 2)⁻¹)]
    rw [h3, ← h4]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans ?_
    refine (add_pow_le (abs_nonneg _) (abs_nonneg _) q).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le q 1)) (by positivity)
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => by positivity)
    (((hU R hR q).add hGi).const_mul _) (ae_of_all _ key)).trans ?_
  rw [integral_const_mul, integral_add' (hU R hR q) hGi, integral_mul_const]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right ((hG R hR).le q) (by positivity)

/-- The mean of the probe converges to the Newton pairing of the two sources. -/
theorem probe_mean (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hs : SignDecay β E ν)
    (hm : Compact.Moments β E ν) (he : ErgodicReplacement β E ν) (hl : MeanLimit β E ν A)
    (hψ : ∀ x, |ψ x| ≤ 1) (hψM : Within M ψ) (hg : ∀ x, |g x| ≤ 1) (hgL : Within L g) :
    Tendsto (fun R : ℕ => ∫ σ, probe β E M L ψ g R σ ∂ν.toMeasure) atTop
      (𝓝 (A * newtonPair ψ g)) := by
  obtain ⟨m, hm'⟩ := Shell.exists_moderate hm L
  have h1 := probe_near (L := L) hβ hν hs hm he hψ hψM hg le_rfl
  have h2 := (hl L M ψ g hgL hψM).const_mul ⟪E.p, magnetization ν⟫_ℝ
  rw [← mul_assoc, mul_div_cancel₀ _ ha.positive.ne'] at h2
  refine tendsto_of_tendsto_of_dist h2 ?_
  refine squeeze_zero' (Eventually.of_forall fun R => dist_nonneg) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hi := (average_moderate (M := M) zero_le_one (fun x => hψ _) hR
    fun x => hm' R hR _ _ (source_sample le_rfl hg) x).integrable_one
  have hp : Integrable (probe β E M L ψ g R) ν.toMeasure := by
    have hins := isInsensitive_probe (M := M) (L := L) hβ hν ha hψ hg
    obtain ⟨B, hB⟩ := hins.bounded R
    exact (integrable_const B).mono' (hins.measurable R).aestronglyMeasurable (ae_of_all _ hB)
  rw [dist_comm, Real.dist_eq, ← integral_const_mul, ← integral_sub hp (hi.const_mul _)]
  simp only [pow_one]
  exact abs_integral_le_integral_abs

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
