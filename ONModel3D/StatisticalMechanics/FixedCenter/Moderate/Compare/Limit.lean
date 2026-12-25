module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The conditional mean with given outer projections is the limit of means with strong
penalties. The penalties keep the class of actions with an empty axis, so closed
inequalities pass to the conditional mean, research/critical-state/work/moderate.md,
section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram Filter
open LayerBridge.Capacity (penalty)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Topology

section Peak

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] [ρ.IsOpenPosMeasure]

/-- Weights `exp (-n φ)` select the zero set of `φ`. -/
theorem tendsto_peak {φ Φ : X → ℝ} (hφ : Continuous φ) (hΦ : Continuous Φ) (h0 : ∀ x, 0 ≤ φ x)
    {x₀ : X} (hx : φ x₀ = 0) (hz : ∀ x, φ x = 0 → Φ x = Φ x₀) :
    Tendsto (fun n : ℕ => (∫ x, Φ x * Real.exp (-(n * φ x)) ∂ρ) /
      ∫ x, Real.exp (-(n * φ x)) ∂ρ) atTop (𝓝 (Φ x₀)) := by
  have ce (n : ℕ) : Continuous fun x => Real.exp (-(n * φ x)) := (continuous_const.mul hφ).neg.rexp
  have hi {f : X → ℝ} (hf : Continuous f) : Integrable f ρ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have : Nonempty X := ⟨x₀⟩
  have hρ : ρ ≠ 0 := fun h => (isOpen_univ.measure_pos ρ ⟨x₀, Set.mem_univ _⟩).ne' (by simp [h])
  have : NeZero ρ := ⟨hρ⟩
  have hZ (n : ℕ) : 0 < ∫ x, Real.exp (-(n * φ x)) ∂ρ := integral_exp_pos (hi (ce n))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, |Φ x - Φ x₀| ≤ ε / 2 ∨ δ ≤ φ x := by
    let K : Set X := {x | ε / 2 ≤ |Φ x - Φ x₀|}
    have hK : IsCompact K :=
      (isClosed_le continuous_const (hΦ.sub continuous_const).abs).isCompact
    by_cases hn : K.Nonempty
    · obtain ⟨k, hk, hmin⟩ := hK.exists_isMinOn hn hφ.continuousOn
      refine ⟨φ k, lt_of_le_of_ne (h0 k) fun h => ?_, fun x => ?_⟩
      · have h1 : ε / 2 ≤ |Φ k - Φ x₀| := hk
        rw [hz k h.symm, sub_self, abs_zero] at h1
        linarith only [h1, hε]
      · by_cases hx : x ∈ K
        · exact .inr (hmin hx)
        · exact .inl (not_le.mp hx).le
    · exact ⟨1, one_pos, fun x => .inl (not_le.mp fun h => hn ⟨x, h⟩).le⟩
  have hΨ : Continuous fun x => Φ x - Φ x₀ := hΦ.sub continuous_const
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hΨ.continuousOn
  let A : Set X := {x | φ x < δ / 2}
  have hA : IsOpen A := isOpen_lt hφ continuous_const
  have hm : 0 < ρ.real A := ENNReal.toReal_pos (hA.measure_pos ρ ⟨x₀, by
    change φ x₀ < δ / 2
    rw [hx]
    exact half_pos hδ⟩).ne' (measure_ne_top _ _)
  have hlow (n : ℕ) : ρ.real A * Real.exp (-(n * (δ / 2))) ≤ ∫ x, Real.exp (-(n * φ x)) ∂ρ := by
    calc _ = ∫ _ in A, Real.exp (-(n * (δ / 2))) ∂ρ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in A, Real.exp (-(n * φ x)) ∂ρ := setIntegral_mono_on
          (integrable_const _).integrableOn (hi (ce n)).integrableOn hA.measurableSet fun x hx =>
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt hx)
              (Nat.cast_nonneg n)))
      _ ≤ _ := setIntegral_le_integral (hi (ce n)) (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (Set.mem_univ _))
  have hup (n : ℕ) : |(∫ x, Φ x * Real.exp (-(n * φ x)) ∂ρ) / (∫ x, Real.exp (-(n * φ x)) ∂ρ) -
      Φ x₀| ≤ ε / 2 + M * ρ.real Set.univ / ρ.real A * Real.exp (-(δ / 2)) ^ n := by
    have h1 : (∫ x, Φ x * Real.exp (-(n * φ x)) ∂ρ) / (∫ x, Real.exp (-(n * φ x)) ∂ρ) - Φ x₀ =
        (∫ x, (Φ x - Φ x₀) * Real.exp (-(n * φ x)) ∂ρ) / ∫ x, Real.exp (-(n * φ x)) ∂ρ := by
      rw [eq_div_iff (hZ n).ne', sub_mul, div_mul_cancel₀ _ (hZ n).ne', ← integral_const_mul,
        ← integral_sub (f := fun x => Φ x * Real.exp (-(n * φ x)))
          (g := fun x => Φ x₀ * Real.exp (-(n * φ x)))
          (hi (hΦ.mul (ce n))) (hi (continuous_const.mul (ce n)))]
      exact integral_congr_ae (ae_of_all _ fun x => (sub_mul _ _ _).symm)
    have h2 : |∫ x, (Φ x - Φ x₀) * Real.exp (-(n * φ x)) ∂ρ| ≤
        ε / 2 * ∫ x, Real.exp (-(n * φ x)) ∂ρ + M * Real.exp (-(n * δ)) * ρ.real Set.univ := by
      refine abs_integral_le_integral_abs.trans ?_
      have h3 : ε / 2 * ∫ x, Real.exp (-(n * φ x)) ∂ρ + M * Real.exp (-(n * δ)) * ρ.real Set.univ =
          ∫ x, (ε / 2 * Real.exp (-(n * φ x)) + M * Real.exp (-(n * δ))) ∂ρ := by
        rw [integral_add (f := fun x => ε / 2 * Real.exp (-(n * φ x)))
            (g := fun _ => M * Real.exp (-(n * δ)))
            (hi (continuous_const.mul (ce n))) (integrable_const _),
          integral_const_mul, integral_const, smul_eq_mul, mul_comm (ρ.real Set.univ)]
      rw [h3]
      refine integral_mono (hi ((hΦ.sub continuous_const).mul (ce n)).abs)
        (hi ((continuous_const.mul (ce n)).add continuous_const)) fun x => ?_
      change |(Φ x - Φ x₀) * Real.exp (-(n * φ x))| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rcases hδ1 x with h | h
      · exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
          (le_add_of_nonneg_right (mul_nonneg hM0 (Real.exp_pos _).le))
      · refine (mul_le_mul (hM x (Set.mem_univ _)) (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)))) (Real.exp_pos _).le hM0).trans
            (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (Real.exp_pos _).le))
    rw [h1, abs_div, abs_of_pos (hZ n), div_le_iff₀ (hZ n)]
    refine h2.trans ?_
    rw [add_mul]
    refine add_le_add le_rfl ?_
    have h4 := mul_le_mul_of_nonneg_left (hlow n) (show 0 ≤ M * ρ.real Set.univ / ρ.real A *
      Real.exp (-(δ / 2)) ^ n by positivity)
    refine le_trans (le_of_eq ?_) h4
    have h5 : Real.exp (-(n * δ)) = Real.exp (-(δ / 2)) ^ n * Real.exp (-(n * (δ / 2))) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [h5]
    field_simp
  have ht : Tendsto (fun n : ℕ => ε / 2 + M * ρ.real Set.univ / ρ.real A * Real.exp (-(δ / 2)) ^ n)
      atTop (𝓝 (ε / 2 + M * ρ.real Set.univ / ρ.real A * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      ((Real.exp_lt_exp.mpr (by linarith only [hδ])).trans_eq Real.exp_zero)).const_mul _).const_add _
  rw [mul_zero, add_zero] at ht
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp (ht.eventually_lt_const (half_lt_self hε))
  exact ⟨n₀, fun n h => (Real.dist_eq _ _).trans_lt ((hup n).trans_lt (hn n h))⟩

end Peak

section Look

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
  {H F : (I → Spin N) → ℝ}

/-- The penalty for outer coordinates at `S` which differ from those of `σ`. -/
def pin (a b : Fin N) (S : Finset I) (σ : I → Spin N) (B : ℝ) : (I → Spin N) → ℝ :=
  penalty b a (fun i => if i ∈ S then B else 0) fun i k => (σ i).val k

theorem pin_eq (S : Finset I) (σ η : I → Spin N) (B : ℝ) :
    pin a b S σ B η = -(B * -pin a b S σ 1 η) := by
  simp only [pin, penalty, neg_neg, Finset.mul_sum, ite_mul, zero_mul, one_mul, mul_ite, mul_zero]

theorem pin_nonpos (S : Finset I) (σ η : I → Spin N) : 0 ≤ -pin a b S σ 1 η := by
  rw [pin, penalty, neg_neg]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ite_nonneg zero_le_one le_rfl)
    (Finset.sum_nonneg fun k _ => sq_nonneg _)

omit [Fintype I] [DecidableEq I] in
theorem spinProj_eq_iff (s t : Spin N) : spinProj a b s = spinProj a b t ↔
    ∀ k ∈ (Finset.univ.erase b).erase a, s.val k = t.val k := by
  refine ⟨fun h k hk => ?_, fun h => Subtype.ext (PiLp.ext fun k => h k.val ?_)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hk
    exact congrArg (fun u : Disc a b => u.val ⟨k, h1, (Finset.mem_erase.mp h2).1⟩) h
  · exact Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_univ _⟩⟩

/-- The penalty vanishes exactly at the prescribed outer projections. -/
theorem pin_eq_zero {S : Finset I} {σ η : I → Spin N} (h : -pin a b S σ 1 η = 0) :
    ∀ i ∈ S, spinProj a b (σ i) = spinProj a b (η i) := by
  intro i hi
  rw [pin, penalty, neg_neg, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ite_nonneg zero_le_one le_rfl) (Finset.sum_nonneg fun k _ => sq_nonneg _)] at h
  have h1 := h i (Finset.mem_univ i)
  rw [ite_eq_left hi, one_mul, Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h1
  rw [spinProj_eq_iff]
  exact fun k hk => (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h1 k hk))).symm

theorem pin_self (S : Finset I) (σ : I → Spin N) : -pin a b S σ 1 σ = 0 := by
  simp [pin, penalty, bias]

/-- The penalty reads only outer projections at `S`. -/
theorem pin_graft (S : Finset I) (σ τ η : I → Spin N) (x : I → Circle) :
    pin a b S σ 1 (graft hab S τ η x) = pin a b S σ 1 τ := by
  simp only [pin, penalty]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs with hi
  · refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [bias, (spinProj_eq_iff (a := a) (b := b) _ _).mp
      (Record.spinProj_graft hab hi τ η x) k hk, bias]
  · rw [zero_mul, zero_mul]

theorem continuous_pin (S : Finset I) (σ : I → Spin N) (B : ℝ) : Continuous (pin a b S σ B) :=
  continuous_penalty a b _ _

/-- The conditional mean is the limit of means with strong penalties. -/
theorem tendsto_look (hH : Continuous H) (hF : Continuous F) (S : Finset I) (σ : I → Spin N) :
    Tendsto (fun n : ℕ => mean (fun η => H η + pin a b S σ n η) F) atTop
      (𝓝 (look hab H F S σ)) := by
  have : (prior I N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure fun _ : I => sphereLaw N
  let φ (η : I → Spin N) : ℝ := -pin a b S σ 1 η
  have hφ : Continuous φ := (continuous_pin S σ 1).neg
  have key {F : (I → Spin N) → ℝ} (hF : Continuous F) : Tendsto (fun n : ℕ =>
      (∫ η, F η * Real.exp (H η + pin a b S σ n η) ∂prior I N) /
        ∫ η, Real.exp (-(n * φ η)) ∂prior I N) atTop
          (𝓝 (∫ q, F (graft hab S σ q.1 q.2) * Real.exp (H (graft hab S σ q.1 q.2))
            ∂Record.fresh I N)) := by
    let Φ (τ : I → Spin N) : ℝ := ∫ q, F (graft hab S τ q.1 q.2) *
      Real.exp (H (graft hab S τ q.1 q.2)) ∂Record.fresh I N
    have hΦ : Continuous Φ := Record.continuous_average hab (hF.mul hH.rexp) S
    have h1 := tendsto_peak (prior I N) hφ hΦ (pin_nonpos S σ) (pin_self S σ) fun τ hτ =>
      integral_congr_ae (ae_of_all _ fun q => by
        dsimp only
        rw [Record.graft_congr hab (pin_eq_zero hτ)])
    refine h1.congr fun n => congrArg (· / _) ?_
    have hc : Continuous fun η => F η * Real.exp (H η + pin a b S σ n η) :=
      hF.mul (hH.add (continuous_pin S σ n)).rexp
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    rw [Record.integral_graft hab S hc.measurable fun η => hM η (Set.mem_univ _)]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only [Φ, φ]
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    rw [pin_eq S σ _ (n : ℝ), pin_graft, Real.exp_add, mul_assoc]
  have h1 := key (F := fun _ => 1) continuous_const
  have h2 := (key hF).div h1 (by
    simp only [one_mul]
    exact (Record.weight_pos hab hH σ).ne')
  simp only [one_mul] at h2
  refine h2.congr fun n => ?_
  have hZ : 0 < ∫ η, Real.exp (-(n * φ η)) ∂prior I N := integral_exp_pos
    ((continuous_const.mul hφ).neg.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  exact div_div_div_cancel_right₀ hZ.ne' _ _

/-- The conditional law of an action with an empty axis is a limit of such actions. -/
theorem Easy.exists_limit {E : Type} [Fintype E] {hab : a ≠ b} {J : E → ℝ} {g : I → ℝ}
    {U : (I → Spin N) → ℝ} (h : Easy hab J g U) (u v : E → I) (S : Finset I) (σ : I → Spin N) :
    ∃ V : ℕ → (I → Spin N) → ℝ, (∀ n, Easy hab J g (V n)) ∧
      ∀ F : (I → Spin N) → ℝ, Continuous F →
        Tendsto (fun n => mean (Large.Plane.energy a u v J g (V n)) F) atTop
          (𝓝 (look hab (Large.Plane.energy a u v J g U) F S σ)) := by
  refine ⟨fun n η => U η + pin a b S σ n η, fun n => h.penalize (fun i =>
    ite_nonneg (Nat.cast_nonneg n) le_rfl) _, fun F hF => ?_⟩
  refine (tendsto_look hab (h.continuous_energy u v) hF S σ).congr fun n => ?_
  refine congrArg (fun H => mean H F) (funext fun η => ?_)
  simp only [Large.Plane.energy, add_assoc]

end Look

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
