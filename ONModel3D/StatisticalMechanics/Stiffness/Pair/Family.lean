module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Act
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dual
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Law
import Mathlib.Tactic.Linarith

/-! A family of rough cuts for one reading, with all budgets and with the pairing of
its actual rotation. The quadrant derivatives paired with a smooth average of the
potential give the limit constant, continuity/scalar-variance/slice.md, (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover quench IsAligned)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (bulk sample Within
  ErgodicReplacement MeanLimit)
open Cut (extent inset rough IsWeight IsBudget SignDecay)
open Decouple (Budget total IsPrediction)
open Mark (Axes)
open Walk (speed)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open scoped ENNReal InnerProductSpace Topology

variable {N : ℕ+} {β A : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C : ℝ} {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ}
  {M M' L : ℕ} {h ψ g : RealTest}

/-- The rough cuts of one reading F with quadrant derivatives D and rotations V. The
pairing of V with a reading of bounded fourth moment is close to the constant ℓ. -/
structure Cuts (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : ℕ → SpinConfiguration N → ℝ) (ℓ : RealTest → ℝ) (K : Site → SpinConfiguration N → ℝ)
    (w : ℝ → ℕ → Finset Site → ℝ) (C : ℝ) (D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ) : Prop where
  weight : IsWeight E ν K
  nonneg : 0 ≤ C
  budget : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), IsBudget β E ν K (w ε) ε C F (D ε)
  actual : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4),
    IsActual β E ν (3/2) (fun R => rough β ν (extent R) (w ε R) (F R)) (V ε)
  pairing : ∀ (M : ℕ) (b : RealTest), Within M b → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4),
    ∀ᶠ R in atTop, ∀ Ψ : SpinConfiguration N → ℝ, Measurable Ψ → (∃ c, ∀ σ, |Ψ σ| ≤ c) → ∀ B : ℝ,
      ∫ σ, Ψ σ ^ 4 ∂ν.toMeasure ≤ B →
        |∫ σ, total M R b (V ε R) σ * Ψ σ ∂ν.toMeasure - ℓ b * ∫ σ, Ψ σ ∂ν.toMeasure| ≤
          (C' + B) * ε ^ (1/8 : ℝ)

theorem abs_speed (hβ : 0 ≤ β) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    |speed β E x η| ≤ 1 :=
  (abs_of_nonneg (Walk.speed_nonneg hβ E x η)).trans_le (Walk.speed_le_one β E x η hβ)

/-- The velocity does not increase the budget. -/
theorem Cuts.isPrediction (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 ≤ β)
    (ht : IsTranslationInvariant ν) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/4)) :
    IsPrediction β E ν (3/2) (fun R => rough β ν (extent R) (w ε R) (F R)) (V ε) (D ε) where
  rotation := (hc.actual ε hε).rotation
  gradient := (hc.budget ε hε).gradient
  actual := (hc.actual ε hε).actual
  shared := (hc.actual ε hε).shared
  quadrant := by
    have hb := hc.budget ε hε
    have h1 := budget_of_weighted (f := fun R x η => speed β E x η * D ε R x η) (c := C / ε) ht hc.weight
      (div_nonneg hc.nonneg hε.1.le) (by
        filter_upwards [hb.gradient] with R hR x
        exact (Walk.measurable_speed hβ E x).aestronglyMeasurable.mul (hR.measurable_deriv x)) (by
        filter_upwards [hb.budget] with R hR
        rw [div_div]
        refine le_trans (_root_.tsum_le_tsum fun x => lintegral_mono fun η => ?_) hR
        refine pow_le_pow_left' (eNorm_le_iff_norm_le.mpr ?_) 2
        rw [mul_div_assoc, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_speed hβ E x η))
    simpa only [Decouple.speed_cover] using h1

/-- An average of the potential is bounded at each scale. -/
theorem exists_average_bound (hβ : 0 ≤ β) (E : Axes N) (M' L R : ℕ) (ψ g : RealTest) :
    ∃ B : ℝ, ∀ η : SpinConfiguration N,
      |Compact.average M' R ψ fun x => bulk β E R (box (L * R)) (sample R g) x η| ≤ B := by
  let b := (∑ y ∈ box (L * R), |sample R g y|) / (R:ℝ) ^ 2
  refine ⟨(∑ x ∈ box (M' * R), |sample R ψ x| * b) / (R:ℝ) ^ 3, fun η => ?_⟩
  rw [Compact.average, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 3)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)) (by positivity)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Strip.abs_bulk_le hβ E R _ _ x η) (abs_nonneg _)

theorem measurable_average (hβ : 0 ≤ β) (E : Axes N) (M' L R : ℕ) (ψ g : RealTest) :
    Measurable fun η : SpinConfiguration N =>
      Compact.average M' R ψ fun x => bulk β E R (box (L * R)) (sample R g) x η :=
  (Finset.measurable_fun_sum _ fun x _ => (Strip.measurable_bulk hβ E R _ _ x).const_mul _).div_const _

/-- The pairing of the derivatives with a smooth average of the potential. -/
theorem Cuts.smooth (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 < β) (hν : IsPhase β ν)
    (ha : IsAligned E ν) (hs : SignDecay β E ν) (hm : Compact.Moments β E ν)
    (he : ErgodicReplacement β E ν) (hl : MeanLimit β E ν A)
    (hh : Within M h) (hψ : ∀ x, |ψ x| ≤ 1) (hψM : Within M' ψ)
    (hg : ∀ x, |g x| ≤ 1) (hgL : Within L g) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ θ : ℝ, 0 < θ → ∀ᶠ R : ℕ in atTop,
      (∀ x ∈ box (M * R), Integrable (fun η => sample R h x * (speed β E x η *
        Compact.average M' R ψ (fun y => bulk β E R (box (L * R)) (sample R g) y η)) * D ε R x η)
          (shade E ν).toMeasure) ∧
      |act E ν R (box (M * R)) (fun x η => sample R h x * (speed β E x η *
        Compact.average M' R ψ fun y => bulk β E R (box (L * R)) (sample R g) y η)) (D ε R) -
          ℓ h * (A / ⟪E.p, magnetization ν⟫_ℝ * newtonPair ψ g)| ≤ C' * ε ^ (1/8 : ℝ) + θ := by
  let a := ⟪E.p, magnetization ν⟫_ℝ
  have ha0 : 0 < a := ha.positive
  obtain ⟨C₁, hC₁, hp⟩ := hc.pairing M h hh
  obtain ⟨B, hB, hpm⟩ := Decouple.exists_pairing_moment (E := E) hβ hν ha (max M' L) (m := 4) (by norm_num)
  obtain ⟨bh, hbh, hbh'⟩ := Compact.exists_sample_le h
  have hins := isInsensitive_probe (M := M') (L := L) hβ hν ha hψ hg
  have hnear := probe_near (L := L) hβ hν hs hm he hψ hψM hg (q := 4) (by norm_num)
  have hmean := probe_mean hβ hν ha hs hm he hl hψ hψM hg hgL
  refine ⟨a⁻¹ * (C₁ + B), by positivity, fun ε hε θ hθ => ?_⟩
  let Φ (R : ℕ) (η : SpinConfiguration N) :=
    Compact.average M' R ψ fun y => bulk β E R (box (L * R)) (sample R g) y η
  let P (R : ℕ) := probe β E M' L ψ g R
  let Δ (R : ℕ) (η : SpinConfiguration N) := P R η - a * Φ R η
  let κ := ∫ η, K 0 η ^ 4 ∂(shade E ν).toMeasure
  let q (t : ℝ) := √(C / ε * ((2 * M + 1) ^ 3 * (√κ * √(bh ^ 4 * t))))
  have hq : Tendsto (fun R => q (∫ σ, |Δ R σ| ^ 4 ∂ν.toMeasure)) atTop (𝓝 0) := by
    have h1 : Continuous q := by fun_prop
    have h2 : q 0 = 0 := by simp [q]
    rw [← h2]
    exact (h1.tendsto 0).comp hnear
  have hθ' : 0 < a * θ / 3 := by positivity
  have e2 := (Decouple.physical hβ hν ha (3/2) (by norm_num) _ _ _ (hc.isPrediction hβ.le hν.stationary hε) _ hins M h hh).eventually
    (Metric.ball_mem_nhds 0 hθ')
  have e4 := (hmean.const_mul (ℓ h)).eventually (Metric.ball_mem_nhds _ hθ')
  filter_upwards [hq.eventually (ge_mem_nhds hθ'), e2, hp ε hε, e4, eventually_ge_atTop 1,
    isFlux_of_budget hc.weight hc.nonneg hε.1 (hc.budget ε hε)] with R h1 h2 h3 h4 hR h5
  have hPm : Measurable (P R) := hins.measurable R
  have hΦm : Measurable (Φ R) := measurable_average hβ.le E M' L R ψ g
  obtain ⟨b₁, hb₁⟩ := hins.bounded R
  obtain ⟨b₂, hb₂⟩ := exists_average_bound hβ.le E M' L R ψ g
  have hsp (x : Site) := Walk.measurable_speed hβ.le E x
  have hbd {f : SpinConfiguration N → ℝ} {b : ℝ} (hf : ∀ η, |f η| ≤ b) (x : Site) (η : SpinConfiguration N) :
      |sample R h x * (speed β E x η * f η)| ≤ bh * b := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul (hbh' R x) ?_ (by positivity) hbh
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_speed hβ.le E x η)).trans (hf η)
  have i1 (x : Site) : Integrable (fun η => sample R h x * (speed β E x η * Φ R η) * D ε R x η)
      (shade E ν).toMeasure :=
    h5.integrable hc.weight hν.stationary x (((hsp x).mul hΦm).const_mul _) (hbd hb₂ x)
  have i2 (x : Site) : Integrable (fun η => sample R h x * (speed β E x η * P R η) * D ε R x η)
      (shade E ν).toMeasure :=
    h5.integrable hc.weight hν.stationary x (((hsp x).mul hPm).const_mul _) (hbd hb₁ x)
  refine ⟨fun x _ => i1 x, ?_⟩
  have hΔm : Measurable (Δ R) := hPm.sub (hΦm.const_mul a)
  have hΔb (η : SpinConfiguration N) : |Δ R η| ≤ b₁ + a * b₂ := by
    refine (abs_sub _ _).trans (add_le_add (hb₁ η) ?_)
    rw [abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left (hb₂ η) ha0.le
  have hΔc (σ : SpinConfiguration N) : Δ R (cover E σ) = Δ R σ := by
    simp only [Δ, P, Φ, probe_cover, Strip.bulk_cover]
  have hΔi : ∫ η, |Δ R η| ^ 4 ∂(shade E ν).toMeasure = ∫ σ, |Δ R σ| ^ 4 ∂ν.toMeasure := by
    rw [Color.integral_shade E ν (hΔm.abs.pow_const 4).aestronglyMeasurable]
    simp only [hΔc]
  let u (x : Site) (η : SpinConfiguration N) := sample R h x * (speed β E x η * Δ R η)
  have hum (x : Site) : Measurable (u x) := ((hsp x).mul hΔm).const_mul _
  have hu := h5.act_fourth (Z := box (M * R)) (u := u) hc.weight hν.stationary
    (div_nonneg hc.nonneg hε.1.le) hR (A := bh ^ 4 * ∫ σ, |Δ R σ| ^ 4 ∂ν.toMeasure)
    (a := (2 * M + 1) ^ 3) (by positivity) (Cut.card_macro_le M hR)
    (fun x _ => MemLp.of_bound (hum x).aestronglyMeasurable _ (ae_of_all _ (hbd hΔb x))) fun x _ => by
      rw [← hΔi, ← integral_const_mul]
      have hi : Integrable (fun η => |Δ R η| ^ 4) (shade E ν).toMeasure := by
        refine (integrable_const ((b₁ + a * b₂) ^ 4)).mono' (hΔm.abs.pow_const 4).aestronglyMeasurable
          (ae_of_all _ fun η => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔb η) 4
      refine integral_mono_of_nonneg (ae_of_all _ fun η => by positivity) (hi.const_mul _)
        (ae_of_all _ fun η => ?_)
      simp only [u, ← mul_pow]
      have h6 := hbd (f := Δ R) (b := |Δ R η|) (x := x) (η := η)
      rw [← (by decide : Even 4).pow_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hbh' R x) (mul_le_of_le_one_left (abs_nonneg _) (abs_speed hβ.le E x η))
        (by positivity) hbh
  have h6 : |act E ν R (box (M * R)) u (D ε R)| ≤ a * θ / 3 := hu.2.trans h1
  have h7 : act E ν R (box (M * R)) (fun x η => sample R h x * (speed β E x η * P R η)) (D ε R) =
      a * act E ν R (box (M * R)) (fun x η => sample R h x * (speed β E x η * Φ R η)) (D ε R) +
        act E ν R (box (M * R)) u (D ε R) := by
    rw [← act_const_mul, ← act_add (fun x _ => by
      simpa only [mul_assoc] using (i1 x).const_mul a) hu.1]
    refine act_congr fun x _ η => ?_
    simp only [u, Δ]
    ring
  rw [act_eq_total (s := speed β E) (hins.environment R) (fun x σ => Decouple.speed_cover β E x σ)
    fun x _ => i2 x] at h7
  have h8 := h3 (P R) hPm ⟨b₁, hb₁⟩ B (by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun σ => ?_)))
      (hpm R hR _ _ _ _ (source_sample (le_max_left M' L) hψ) (source_sample (le_max_right M' L) hg))
    exact ((by decide : Even 4).pow_abs _).symm)
  rw [Real.dist_eq, sub_zero] at h2
  rw [Real.dist_eq] at h4
  set S := act E ν R (box (M * R)) (fun x η => sample R h x * (speed β E x η * Φ R η)) (D ε R)
  have h9 : a * (S - ℓ h * (A / a * newtonPair ψ g)) = a * S - ℓ h * (A * newtonPair ψ g) := by
    field_simp
  have h10 : |a * (S - ℓ h * (A / a * newtonPair ψ g))| ≤ (C₁ + B) * ε ^ (1/8 : ℝ) + a * θ := by
    rw [h9]
    have t1 := abs_le.mp h6
    have t2 := abs_lt.mp h2
    have t3 := abs_le.mp h8
    have t4 := abs_lt.mp h4
    exact abs_le.mpr ⟨by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2],
      by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]⟩
  rw [abs_mul, abs_of_pos ha0] at h10
  have h11 : a * (a⁻¹ * (C₁ + B) * ε ^ (1/8 : ℝ) + θ) = (C₁ + B) * ε ^ (1/8 : ℝ) + a * θ := by
    field_simp
  rw [← h11] at h10
  exact le_of_mul_le_mul_left h10 ha0

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
