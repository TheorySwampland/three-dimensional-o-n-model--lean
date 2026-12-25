module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Swap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Result

/-! The double label of an inner scale against the sine of its smoothed square, under two far
Laplace windows: the remainder of the sine by the third moment and the replacement by
`Domination`, arrival/remote.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window window window_add window_smul continuous_window)
open Ratio (wave relative relative_pos)
open Ratio.Far (seed seed_nonneg seed_le)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem continuous_far' (w w' : Window) : Continuous (far (N := N) i j w w') :=
  Complex.continuous_re.comp ((continuous_window i j w).mul (continuous_window i j w'))

theorem far_split (n : ℕ) (σ : SpinConfiguration N) : far i j (wave n) (wave n) σ =
    far i j (half true n) (half true n) σ - far i j (half true n) (half false n) σ -
      far i j (half false n) (half true n) σ + far i j (half false n) (half false n) σ := by
  have e : wave n = half true n + (-1 : ℝ) • half false n := by rw [wave_half]; module
  have h : window i j (wave n) σ = window i j (half true n) σ - window i j (half false n) σ := by
    rw [e, window_add, window_smul]; push_cast; ring
  simp only [far]
  rw [h, ← Complex.sub_re, ← Complex.sub_re, ← Complex.add_re]
  congr 1; ring

theorem signed_le {G : SpinConfiguration N → ℝ} (hG : Continuous G) {n : ℕ} {b : ℝ}
    (hb : ∀ s s' : Bool, |∫ σ, G σ * far i j (half s n) (half s' n) σ ∂ν.toMeasure| ≤ b) :
    |∫ σ, G σ * far i j (wave n) (wave n) σ ∂ν.toMeasure| ≤ 4 * b := by
  have hi (s s' : Bool) : Integrable (fun σ => G σ * far i j (half s n) (half s' n) σ) ν.toMeasure :=
    (hG.mul (continuous_far' _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : ∫ σ, G σ * far i j (wave n) (wave n) σ ∂ν.toMeasure =
      ∫ σ, G σ * far i j (half true n) (half true n) σ ∂ν.toMeasure -
        ∫ σ, G σ * far i j (half true n) (half false n) σ ∂ν.toMeasure -
          ∫ σ, G σ * far i j (half false n) (half true n) σ ∂ν.toMeasure +
            ∫ σ, G σ * far i j (half false n) (half false n) σ ∂ν.toMeasure := by
    rw [← integral_sub (hi _ _) (hi _ _)]
    have i1 : Integrable (fun σ => G σ * far i j (half true n) (half true n) σ -
        G σ * far i j (half true n) (half false n) σ) ν.toMeasure := (hi _ _).sub (hi _ _)
    rw [← integral_sub i1 (hi _ _)]
    have i2 : Integrable (fun σ => G σ * far i j (half true n) (half true n) σ -
        G σ * far i j (half true n) (half false n) σ -
          G σ * far i j (half false n) (half true n) σ) ν.toMeasure := i1.sub (hi _ _)
    rw [← integral_add i2 (hi _ _)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [far_split]; ring
  have h1 := abs_le.mp (hb true true)
  have h2 := abs_le.mp (hb true false)
  have h3 := abs_le.mp (hb false true)
  have h4 := abs_le.mp (hb false false)
  rw [e, abs_le]
  constructor <;> linarith

theorem sine_compare (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ M a₀ : ℕ, ∀ a ≥ a₀,
      ∀ n ≥ a + M, ∀ (w : ℕ) (δ t : ℝ), 0 < δ → 0 < t →
        ∫ σ, ‖gap2 i j a w (relative i j ν a) σ‖ ^ 2 ∂ν.toMeasure ≤ δ / 4 ^ a →
          |∫ σ, (t * 2 ^ a * hard i j a (relative i j ν a) σ - Real.sin (t * 2 ^ a * soft i j a w σ)) *
            far i j (wave n) (wave n) σ ∂ν.toMeasure| ≤ C * (t * 2 ^ a) * (t ^ 2 + √δ + ε / t) := by
  obtain ⟨R, hR, hrem⟩ := remainder h hij
  obtain ⟨K, hK, M₁, m₁, hthird⟩ := third_moment (by omega) h hij hq
  obtain ⟨E, hE, hex⟩ := exchange hN h hij hq
  refine ⟨4 * (R * (K * 64 ^ 3) + E), by positivity, fun ε hε => ?_⟩
  obtain ⟨M₂, m₂, hex⟩ := hex ε hε
  refine ⟨M₁ + M₂, m₁ + m₂, fun a ha n hn w δ t hδ ht hgap => ?_⟩
  set u := relative i j ν a
  have hu : 0 < u := relative_pos h hij a
  set r := t * 2 ^ a with hr
  have hr0 : 0 < r := by positivity
  have ch := continuous_hard (i := i) (j := j) (N := N) a u
  have cs := continuous_soft (i := i) (j := j) (N := N) a w
  have b1 (s s' : Bool) : |∫ σ, (r * hard i j a u σ - Real.sin (r * hard i j a u σ)) *
      far i j (half s n) (half s' n) σ ∂ν.toMeasure| ≤ R * (K * 64 ^ 3) * (r * t ^ 2) := by
    have h1 := hrem (box (2 ^ a)) (fun x => seed (2 ^ a) x / u) (half s n) (half s' n) r
      (fun x => div_nonneg (seed_nonneg _ x) hu.le) (half_nonneg s n) (half_nonneg s' n)
    have h2 := hthird a (by omega) n (by omega) s s' (fun x => seed (2 ^ a) x / u) (64 / u) fun x => by
      refine ⟨div_nonneg (seed_nonneg _ x) hu.le, ?_⟩
      have h3 := seed_le (2 ^ a) x
      push_cast at h3
      rw [← pow_mul, mul_comm a 3] at h3
      rw [div_div, div_le_div_iff₀ hu (by positivity)]
      calc _ = seed (2 ^ a) x * 2 ^ (3 * a) * u := by ring
        _ ≤ 64 * u := mul_le_mul_of_nonneg_right h3 hu.le
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    rw [abs_of_pos hr0, hr, show (4:ℝ) ^ a = 2 ^ a * 2 ^ a by rw [← mul_pow]; norm_num]
    change R * _ * (K * (64 / u) ^ 3 * u ^ 3 / _) = _
    field_simp
  have b2 (s s' : Bool) := hex a (by omega) n (by omega) w u δ t hδ ht hgap s s'
  have key (s s' : Bool) : |∫ σ, (r * hard i j a u σ - Real.sin (r * soft i j a w σ)) *
      far i j (half s n) (half s' n) σ ∂ν.toMeasure| ≤
        (R * (K * 64 ^ 3) + E) * r * (t ^ 2 + √δ + ε / t) := by
    have i1 : Integrable (fun σ => (r * hard i j a u σ - Real.sin (r * hard i j a u σ)) *
        far i j (half s n) (half s' n) σ) ν.toMeasure :=
      (((continuous_const.mul ch).sub (Real.continuous_sin.comp (continuous_const.mul ch))).mul
        (continuous_far' _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have i2 : Integrable (fun σ => (Real.sin (r * hard i j a u σ) - Real.sin (r * soft i j a w σ)) *
        far i j (half s n) (half s' n) σ) ν.toMeasure :=
      (((Real.continuous_sin.comp (continuous_const.mul ch)).sub
        (Real.continuous_sin.comp (continuous_const.mul cs))).mul
          (continuous_far' _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have e : ∫ σ, (r * hard i j a u σ - Real.sin (r * soft i j a w σ)) *
        far i j (half s n) (half s' n) σ ∂ν.toMeasure =
          ∫ σ, (r * hard i j a u σ - Real.sin (r * hard i j a u σ)) *
            far i j (half s n) (half s' n) σ ∂ν.toMeasure +
          ∫ σ, (Real.sin (r * hard i j a u σ) - Real.sin (r * soft i j a w σ)) *
            far i j (half s n) (half s' n) σ ∂ν.toMeasure := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (.of_forall fun σ => by ring)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (b1 s s') (b2 s s')).trans ?_)
    have e2 : E * 2 ^ a * (t * √δ + ε) = E * r * (√δ + ε / t) := by rw [hr]; field_simp
    rw [e2]
    have p1 : 0 ≤ R * (K * 64 ^ 3) * r * (√δ + ε / t) := by positivity
    have p2 : 0 ≤ E * r * t ^ 2 := by positivity
    linarith
  refine (signed_le ((continuous_const.mul ch).sub
    (Real.continuous_sin.comp (continuous_const.mul cs))) key).trans (le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
