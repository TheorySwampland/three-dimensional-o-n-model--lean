module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Error
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Close
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The transport identity of the balanced potential, continuity/balance.md (1). The
error is small compared with the norm of order six of the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Span (sway)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ENNReal InnerProductSpace

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ}

theorem sloped_coefficient {b : ℝ} {R : ℕ} (hβ : 0 ≤ β) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hR : Span.reach n ≤ R) {g : Site → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (h : ∀ k ∈ reading L R, (∃ D, Steep E ν (reading L R) k (lead β E n c d₀ L R) D b) ∧
      ∃ D, Steep E ν (reading L R) k (offset β E n c d₀ L R g) D b) :
    (∃ K, Sloped E (reading L R) (lead β E n c d₀ L R) K ∧ ∀ k ∈ reading L R,
      eLpNorm (fun η => sway E k η * K k η) low (shade E ν).toMeasure ≤ ENNReal.ofReal b) ∧
    ∃ K, Sloped E (reading L R) (offset β E n c d₀ L R g) K ∧ ∀ k ∈ reading L R,
      eLpNorm (fun η => sway E k η * K k η) low (shade E ν).toMeasure ≤ ENNReal.ofReal b := by
  have hd := lead_congr (β := β) (E := E) (c := c) (d₀ := d₀) hn hL hR g
  refine ⟨Sloped.of_steep (reading_nonempty L R) (measurable_lead hβ E hn c d₀ L R) (fun η => ?_)
    hd.1 fun k hk => (h k hk).1, Sloped.of_steep (reading_nonempty L R)
      (measurable_offset hβ E hn c d₀ L R g) (abs_offset_le hβ E n c d₀ L R hg) hd.2
        fun k hk => (h k hk).2⟩
  have h1 := lead_mem β E n c d₀ L R η
  rw [abs_of_nonneg h1.1]
  exact h1.2

theorem transportsBalanced (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hc : 0 < c) (hd : 0 < d₀) (hs : Span.HasSpan β E ν n) (hm : Compact.Moments β E ν)
    (hdec : Span.HasDecay β E ν E.p) (htail : Retain.HasPowerTail β E ν E.p)
    (ht : Transports β E ν)
    (h1 : Tendsto (fun R : ℕ => ∫ η, |lead β E n c d₀ L R η - 1| ∂(shade E ν).toMeasure) atTop (𝓝 0))
    (h2 : ∀ g : RealTest, Within L g → (∀ x, |g x| ≤ 1) → ∫ x, g x = 0 →
      Tendsto (fun R : ℕ => ∫ η, |offset β E n c d₀ L R (sample R g) η| ∂(shade E ν).toMeasure)
        atTop (𝓝 0)) : TransportsBalanced β E ν n c d₀ L := by
  intro g hg hg1 h0
  have hpos : Span.IsPositive β E ν := hs.positive
  obtain ⟨b, hb, hcoef⟩ := exists_coefficient_steep hβ hs hdec htail hc hd hL
  obtain ⟨A, hA, hpace⟩ := exists_pace_norm hβ.le hm hdec htail L
  obtain ⟨C, hC, hwin⟩ := exists_window_bound hβ hν ha L
  let s₁ (R : ℕ) : ℝ := (∫ η, |lead β E n c d₀ L R η - 1| ∂(shade E ν).toMeasure) ^ (1/3 : ℝ)
  let s₂ (R : ℕ) : ℝ := (∫ η, |offset β E n c d₀ L R (sample R g) η| ∂(shade E ν).toMeasure) ^ (1/3 : ℝ)
  let T : ℝ := (4 * L + 3) ^ 3 * (A * b)
  have hT : 0 ≤ T := by positivity
  let e (R : ℕ) : ℝ := (s₁ R + s₂ R) * √C + 2 * T * (√(R:ℝ))⁻¹
  refine ⟨e, ?_, ?_⟩
  · have hz : (0:ℝ) ^ (1/3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have k1 : Tendsto s₁ atTop (𝓝 0) := by
      have h := h1.rpow_const (p := 1/3) (.inr (by norm_num))
      rwa [hz] at h
    have k2 : Tendsto s₂ atTop (𝓝 0) := by
      have h := (h2 g hg hg1 h0).rpow_const (p := 1/3) (.inr (by norm_num))
      rwa [hz] at h
    have k3 : Tendsto (fun R : ℕ => (√(R:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h := ((k1.add k2).mul_const √C).add (k3.const_mul (2 * T))
    rw [add_zero, zero_mul, mul_zero, add_zero] at h
    exact h
  filter_upwards [hwin, eventually_ge_atTop (max 1 (Span.reach n))] with R hW hR G D B hG hB hG6 hGB
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hs1 : ∀ x, |sample R g x| ≤ 1 := fun x => hg1 _
  have ho1 : ∀ x, |(1 : Site → ℝ) x| ≤ 1 := fun x => by simp
  let μ := (shade E ν).toMeasure
  let Q := box (L * R)
  let α := lead β E n c d₀ L R
  let γ := offset β E n c d₀ L R (sample R g)
  have hαm : Measurable α := measurable_lead hβ.le E hn c d₀ L R
  have hγm : Measurable γ := measurable_offset hβ.le E hn c d₀ L R _
  have hα1 (η) : |α η| ≤ 1 := by
    have h := lead_mem β E n c d₀ L R η
    rw [abs_of_nonneg h.1]
    exact h.2
  have hγ1 (η) : |γ η| ≤ 1 := abs_offset_le hβ.le E n c d₀ L R hs1 η
  obtain ⟨⟨K, hK, hKn⟩, ⟨K', hK', hKn'⟩⟩ := sloped_coefficient hβ.le hn hL
    ((le_max_right _ _).trans hR) hs1 fun k hk => hcoef R hR _ hs1 k hk
  have hGn : eLpNorm G 6 μ ≤ ENNReal.ofReal B := by
    have e6 : (fun η => |G η| ^ 6) = fun η => G η ^ 6 := funext fun η => Even.pow_abs (by decide) _
    refine eLpNorm_le_of_moment (k := 6) (by norm_num) hG.measurable ?_ hB (by rw [e6]; exact hGB)
    have h := hG6.integrable_norm_pow (p := 6) (by norm_num)
    exact h
  have hb' : 0 ≤ b / (R:ℝ) ^ 3 := by positivity
  obtain ⟨a1, a2⟩ := hK.balance hβ.le ht hpos hR1 hs1 hA hb' hB hKn (hpace R hR1 _ hs1) hG hGn
  obtain ⟨b1, b2⟩ := hK'.balance hβ.le ht hpos hR1 ho1 hA hb' hB hKn' (hpace R hR1 _ ho1) hG hGn
  let I (x : Site) : ℝ := ∫ η, velocity β 0 E Q (sample R g) x η * (α η * D x η) ∂μ
  let J (x : Site) : ℝ := ∫ η, velocity β 0 E Q 1 x η * (γ η * D x η) ∂μ
  have hR2 : (0:ℝ) < (R:ℝ) ^ 2 := by positivity
  have hDi (x) := hG.integrable.2 x
  have hint {w : Site → ℝ} {κ : SpinConfiguration N → ℝ} (hκ : Measurable κ) (h : ∀ η, |κ η| ≤ 1)
      (x : Site) : Integrable (fun η => velocity β 0 E Q w x η * (κ η * D x η)) μ :=
    ((hDi x).bdd_mul hκ.aestronglyMeasurable (.of_forall h)).bdd_mul
      (measurable_velocity hβ.le le_rfl E Q w x).aestronglyMeasurable
        (.of_forall (abs_velocity_le hβ.le le_rfl E Q w x))
  have hterm (x : Site) : ∫ η, (Walk.speed β E x η * balanced β E n c d₀ L R (sample R g) x η +
      balancedShort β E n c d₀ L R (sample R g) x η) * D x η ∂μ = ((R:ℝ) ^ 2)⁻¹ * (I x - J x) := by
    rw [← integral_sub (hint hαm hα1 x) (hint hγm hγ1 x), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with η hη
    have h3 := speed_mul_bulk_add_short (E := E) (L := L) hR1 (sample R g) (hη x).1
    have h4 := speed_mul_bulk_add_short (E := E) (L := L) hR1 1 (hη x).1
    rw [div_eq_inv_mul] at h3 h4
    rw [balanced, balancedShort]
    linear_combination (α η * D x η) * h3 - (γ η * D x η) * h4
  simp only [μ] at hterm
  simp only [hterm]
  refine ⟨(a1.sub b1).mul_left _, ?_⟩
  rw [tsum_mul_left, Summable.tsum_sub a1 b1]
  -- the remaining integrals
  have hcm := (continuous_cover (N := N) E).measurable
  have hmap {f : SpinConfiguration N → ℝ} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
      eLpNorm (fun σ => f (cover E σ)) p ν.toMeasure = eLpNorm f p μ :=
    (eLpNorm_map_measure hf hcm.aemeasurable).symm
  have hcomp {f : SpinConfiguration N → ℝ} (hf : AEStronglyMeasurable f μ) :
      AEStronglyMeasurable (fun σ => f (cover E σ)) ν.toMeasure := hf.comp_measurable hcm
  let Δ (w : Site → ℝ) (σ : SpinConfiguration N) : ℝ := ∑ y ∈ Q, w y * ⟪E.q - E.p, (σ y).val⟫_ℝ
  have hΔc (w) : Continuous (Δ w) := continuous_difference E Q w
  have hΔ2 {w : Site → ℝ} (hw : ∀ x, |w x| ≤ 1) :
      eLpNorm (Δ w) 2 ν.toMeasure ≤ ENNReal.ofReal (√C * (R:ℝ) ^ (5/2 : ℝ)) := by
    refine eLpNorm_le_of_moment (k := 2) (by norm_num) (hΔc w).aestronglyMeasurable
      (((hΔc w).abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) (by positivity) ?_
    simp only [sq_abs]
    refine (hW w hw).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hC, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  let ρ : ℝ := (R:ℝ) ^ (5/2 : ℝ)
  have hρ : ρ = (R:ℝ) ^ 2 * √(R:ℝ) := by
    simp only [ρ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hR0]
    norm_num
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hR0 _
  have hs0 : 0 < √(R:ℝ) := Real.sqrt_pos.mpr hR0
  have hGc := hcomp hG.measurable
  have hGcn : eLpNorm (fun σ => G (cover E σ)) 6 ν.toMeasure ≤ ENNReal.ofReal B := by
    rw [hmap hG.measurable]
    exact hGn
  have hbig {κ : SpinConfiguration N → ℝ} (hκ : Measurable κ) (hκ1 : ∀ η, |κ η| ≤ 1) {w : Site → ℝ}
      (hw : ∀ x, |w x| ≤ 1) : |∫ σ, κ (cover E σ) * (G (cover E σ) * Δ w σ) ∂ν.toMeasure| ≤
        (∫ η, |κ η| ∂μ) ^ (1/3 : ℝ) * B * (√C * ρ) := by
    refine abs_integral_window_le (Real.rpow_nonneg (integral_nonneg fun _ => abs_nonneg _) _) hB
      (by positivity) ?_ hGcn (hΔ2 hw) (hcomp hκ.aestronglyMeasurable) hGc (hΔc w).aestronglyMeasurable
    rw [hmap hκ.aestronglyMeasurable]
    exact eLpNorm_three_le hκ hκ1
  have hα2 (η) : |α η - 1| ≤ 1 := by
    have h := lead_mem β E n c d₀ L R η
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.2)]
    change 1 - lead β E n c d₀ L R η ≤ 1
    linarith [h.1]
  have e1 := hbig (hαm.sub_const 1) hα2 hs1
  have e2 := hbig hγm hγ1 ho1
  have hGi : Integrable (fun σ => G (cover E σ)) ν.toMeasure :=
    (integrable_map_measure hG.integrable.1.aestronglyMeasurable hcm.aemeasurable).mp hG.integrable.1
  have hGΔ (w) : Integrable (fun σ => G (cover E σ) * Δ w σ) ν.toMeasure :=
    hGi.mul_bdd (hΔc w).aestronglyMeasurable (.of_forall (abs_difference_le E Q w))
  have e3 : ∫ σ, (α (cover E σ) - 1) * (G (cover E σ) * Δ (sample R g) σ) ∂ν.toMeasure =
      ∫ σ, α (cover E σ) * (G (cover E σ) * Δ (sample R g) σ) ∂ν.toMeasure -
        ∫ σ, G (cover E σ) * Δ (sample R g) σ ∂ν.toMeasure := by
    have hi : Integrable (fun σ => α (cover E σ) * (G (cover E σ) * Δ (sample R g) σ)) ν.toMeasure :=
      (hGΔ _).bdd_mul (hαm.comp hcm).aestronglyMeasurable (.of_forall fun σ => hα1 _)
    rw [← integral_sub hi (hGΔ _)]
    exact integral_congr_ae (.of_forall fun σ => by simp only; ring)
  have e4 : ∫ σ, G (cover E σ) * (Δ (sample R g) σ / ρ) ∂ν.toMeasure =
      (∫ σ, G (cover E σ) * Δ (sample R g) σ ∂ν.toMeasure) / ρ := by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun σ => (mul_div_assoc _ _ _).symm)
  change |((R:ℝ) ^ 2)⁻¹ * (∑' x, I x - ∑' x, J x) / √(R:ℝ) -
    ∫ σ, G (cover E σ) * (Δ (sample R g) σ / ρ) ∂ν.toMeasure| ≤ _
  rw [e4]
  let H := ∫ σ, α (cover E σ) * (G (cover E σ) * Δ (sample R g) σ) ∂ν.toMeasure
  let H' := ∫ σ, γ (cover E σ) * (G (cover E σ) * Δ 1 σ) ∂ν.toMeasure
  let H₀ := ∫ σ, G (cover E σ) * Δ (sample R g) σ ∂ν.toMeasure
  have hcount : (R:ℝ) ^ 2 * ((reading L R).card * (A * (b / (R:ℝ) ^ 3) * B)) ≤ (R:ℝ) ^ 2 * (T * B) := by
    refine mul_le_mul_of_nonneg_left ?_ hR2.le
    refine (mul_le_mul_of_nonneg_right (card_reading_le L hR1) (by positivity)).trans_eq ?_
    simp only [T]
    field_simp
  have f1 : |∑' x, I x - H| ≤ (R:ℝ) ^ 2 * (T * B) := a2.trans hcount
  have f2 : |∑' x, J x - H'| ≤ (R:ℝ) ^ 2 * (T * B) := b2.trans hcount
  have f3 : |H - H₀| ≤ s₁ R * B * (√C * ρ) := by
    rw [← e3]
    exact e1
  have f4 : |H'| ≤ s₂ R * B * (√C * ρ) := e2
  have g1 : ((R:ℝ) ^ 2)⁻¹ * (∑' x, I x - ∑' x, J x) / √(R:ℝ) - H₀ / ρ =
      ((∑' x, I x - H) - (∑' x, J x - H') + (H - H₀) - H') / ρ := by
    rw [hρ]
    field_simp
    ring
  rw [g1, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
  have g2 : |(∑' x, I x - H) - (∑' x, J x - H') + (H - H₀) - H'| ≤
      |∑' x, I x - H| + |∑' x, J x - H'| + |H - H₀| + |H'| :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have g3 : e R * B * ρ = s₁ R * B * (√C * ρ) + s₂ R * B * (√C * ρ) + 2 * ((R:ℝ) ^ 2 * (T * B)) := by
    simp only [e]
    rw [hρ]
    field_simp
  rw [g3]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
