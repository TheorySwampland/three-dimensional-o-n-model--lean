module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Cutoff
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Power
public import Mathlib.Analysis.Analytic.Uniqueness

/-! A functional which kills the Laplacians in a ball is analytic along segments of
cores: when it vanishes on the cores near the center, it vanishes on a segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Finset Metric BoundedContinuousFunction
open scoped ContDiff Laplacian Topology

/-- A functional bounded by the supremum on functions of common bounded support. -/
def Controlled (ℓ : (Space → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ (k : Space → ℝ) (c : ℝ), (∀ x, |k x| ≤ c) → (∀ x, k x ≠ 0 → ‖x‖ ≤ R) →
    |ℓ k| ≤ C * c

theorem Controlled.lift {ℓ : (Space → ℝ) →ₗ[ℝ] ℝ} (hℓ : Controlled ℓ) (R : ℝ) :
    ∃ L : Bounded →L[ℝ] ℝ, ∀ f : Bounded, (∀ x, f x ≠ 0 → ‖x‖ ≤ R) → L f = ℓ f := by
  classical
  obtain ⟨C,hC⟩ := hℓ R
  let cut : (Space → ℝ) →ₗ[ℝ] (Space → ℝ) :=
    { toFun := fun f x => if ‖x‖ ≤ R then f x else 0
      map_add' := fun f g => by funext x; by_cases h : ‖x‖ ≤ R <;> simp [h]
      map_smul' := fun c f => by funext x; by_cases h : ‖x‖ ≤ R <;> simp [h] }
  let c : Bounded →ₗ[ℝ] (Space → ℝ) :=
    { toFun := fun f => f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨(ℓ ∘ₗ cut ∘ₗ c).mkContinuous C fun f => ?_,fun f hf => ?_⟩
  · refine hC _ _ (fun x => ?_) fun x hx => ?_
    · change |if ‖x‖ ≤ R then f x else 0| ≤ _
      split_ifs
      · exact f.norm_coe_le_norm x
      · simp
    · by_contra h
      exact hx (ite_eq_right h)
  · change ℓ (fun x => if ‖x‖ ≤ R then f x else 0) = ℓ f
    congr 1
    funext x
    by_cases h : ‖x‖ ≤ R
    · exact ite_eq_left h
    · rw [ite_eq_right h]
      by_contra h0
      exact h (hf x (Ne.symm h0))

theorem exists_bounded {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ F : Bounded, ⇑F = f := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact ⟨.ofNormedAddCommGroup f hf C hC,rfl⟩

theorem exists_sum {F : Fin 3 → Space → ℝ} (hf : ∀ i, Continuous (F i))
    (hc : ∀ i, HasCompactSupport (F i)) : ∃ G : Bounded, ∀ y, G y = ∑ i, F i y := by
  choose G hG using fun i => exists_bounded (hf i) (hc i)
  exact ⟨∑ i, G i,fun y => by simp [hG]⟩

theorem power_half {a : ℝ} (ha : 0 ≤ a) : (a^2)^(-1/2:ℝ) = a⁻¹ := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ha,← Real.rpow_neg_one]
  norm_num

theorem power_three {a : ℝ} (ha : 0 ≤ a) : (a^2)^(-3/2:ℝ) = a⁻¹^3 := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ha,inv_pow,← Real.rpow_natCast,← Real.rpow_neg ha]
  norm_num

/-- The error of a cutoff along a segment as an analytic curve of bounded functions. -/
theorem exists_curve {x₀ v : Space} (χ : ContDiffBump x₀) (hv : ‖v‖ ≤ χ.rIn/4) :
    ∃ E : ℝ → Bounded, AnalyticOnNhd ℝ E (Set.Ioo (-3/2) (3/2)) ∧
      ∀ t ∈ Set.Ioo (-3/2:ℝ) (3/2), ∀ y, E t y = error χ (x₀ + t • v) y := by
  have hr := χ.rIn_pos
  set r := χ.rIn with hrdef
  let d : Space → ℝ := fun y => max ‖y - x₀‖ r
  have pd (y : Space) : 0 < d y := hr.trans_le (le_max_right _ _)
  have hd : Continuous d := (continuous_norm.comp (continuous_id.sub continuous_const)).max
    continuous_const
  have hdi : Continuous fun y => (d y)⁻¹ := hd.inv₀ fun y => (pd y).ne'
  have hi (y : Space) : ‖y - x₀‖ * (d y)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (pd y)]; exact le_max_left _ _
  have hw (y : Space) : ‖v‖ * (d y)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (pd y)]
    linarith [le_max_right ‖y - x₀‖ r]
  have hχ : Smooth χ := ⟨χ.contDiff,χ.hasCompactSupport⟩
  have hc (i : Fin 3) := (hχ.slope i).smooth.continuous
  obtain ⟨M0,h0⟩ := exists_bounded (f := fun y => (Δ (χ : Space → ℝ)) y * (d y)⁻¹)
    (hχ.laplacian.smooth.continuous.mul hdi) hχ.laplacian.compact.mul_right
  obtain ⟨M1,h1⟩ := exists_sum (F := fun i y => slope χ i y * ((y - x₀) i * (d y)⁻¹^3))
    (fun i => (hc i).mul (by fun_prop)) fun i => (hχ.slope i).compact.mul_right
  obtain ⟨M2,h2⟩ := exists_sum (F := fun i y => slope χ i y * (v i * (d y)⁻¹^3))
    (fun i => (hc i).mul (by fun_prop)) fun i => (hχ.slope i).compact.mul_right
  have hA (y : Space) : |-2 * inner ℝ (y - x₀) v * (d y)⁻¹^2| ≤ 1/2 := by
    have hn := abs_real_inner_le_norm (y - x₀) v
    have hp := inv_pos.mpr (pd y)
    rw [abs_mul,abs_mul,abs_neg,abs_two,abs_of_pos (pow_pos hp 2)]
    calc _ ≤ 2 * (‖y - x₀‖ * ‖v‖) * (d y)⁻¹^2 := by gcongr
      _ = 2 * ((‖y - x₀‖ * (d y)⁻¹) * (‖v‖ * (d y)⁻¹)) := by ring
      _ ≤ 2 * (1 * (1/4)) := by gcongr; exacts [hi y,hw y]
      _ = 1/2 := by norm_num
  have hB (y : Space) : |‖v‖^2 * (d y)⁻¹^2| ≤ 1/16 := by
    rw [← mul_pow,abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ (by have := pd y; positivity) (hw y) 2
      _ = 1/16 := by norm_num
  let A : Bounded := .ofNormedAddCommGroup (fun y => -2 * inner ℝ (y - x₀) v * (d y)⁻¹^2)
    (by fun_prop) (1/2) hA
  let B : Bounded := .ofNormedAddCommGroup (fun y => ‖v‖^2 * (d y)⁻¹^2) (by fun_prop) (1/16) hB
  have hX {t : ℝ} (ht : t ∈ Set.Ioo (-3/2:ℝ) (3/2)) : ‖t • A + t^2 • B‖ < 1 := by
    have h1 : |t| ≤ 3/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    have h2 : t^2 ≤ 9/4 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    refine lt_of_le_of_lt ((norm_le (C := 3/2*(1/2) + 9/4*(1/16)) (by norm_num)).mpr fun y => ?_)
      (by norm_num)
    change |t * (-2 * inner ℝ (y - x₀) v * (d y)⁻¹^2) + t^2 * (‖v‖^2 * (d y)⁻¹^2)| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul t,abs_mul (t^2),abs_of_nonneg (sq_nonneg t)]
    exact add_le_add (mul_le_mul h1 (hA y) (abs_nonneg _) (by norm_num))
      (mul_le_mul h2 (hB y) (abs_nonneg _) (by norm_num))
  refine ⟨fun t => M0 * power (-1/2) (t • A + t^2 • B) -
    (2:ℝ) • ((M1 - t • M2) * power (-3/2) (t • A + t^2 • B)),fun t ht => ?_,fun t ht y => ?_⟩
  · have hq : AnalyticAt ℝ (fun t : ℝ => t • A + t^2 • B) t := by fun_prop
    have hl : AnalyticAt ℝ (fun t : ℝ => M1 - t • M2) t := by fun_prop
    have hP (a : ℝ) : AnalyticAt ℝ (fun t : ℝ => power a (t • A + t^2 • B)) t :=
      AnalyticAt.comp (g := power a) (f := fun t : ℝ => t • A + t^2 • B)
        (power_analytic a (hX ht)) hq
    have h3 : AnalyticAt ℝ (fun t : ℝ => (M1 - t • M2) * power (-3/2) (t • A + t^2 • B)) t :=
      hl.mul (hP (-3/2))
    exact (analyticAt_const.mul (hP (-1/2))).sub ((analyticAt_const (v := (2:ℝ))).smul h3)
  · change M0 y * power (-1/2) (t • A + t^2 • B) y -
      2 * ((M1 y - t * M2 y) * power (-3/2) (t • A + t^2 • B) y) = _
    have hy : (t • A + t^2 • B) y =
      t * (-2 * inner ℝ (y - x₀) v * (d y)⁻¹^2) + t^2 * (‖v‖^2 * (d y)⁻¹^2) := rfl
    rw [power_apply _ (hX ht),power_apply _ (hX ht),h0,h1,h2,hy]
    unfold error
    rcases lt_or_ge ‖y - x₀‖ r with hy | hy
    · obtain ⟨z0,z1⟩ := cutoff_flat χ hy
      simp [z0,z1]
    · have hdy : d y = ‖y - x₀‖ := max_eq_left hy
      have hp : ‖y - x₀‖ ≠ 0 := by linarith
      have he : 1 + (t * (-2 * inner ℝ (y - x₀) v * (d y)⁻¹^2) + t^2 * (‖v‖^2 * (d y)⁻¹^2)) =
          (‖y - (x₀ + t • v)‖ * (d y)⁻¹)^2 := by
        rw [← sub_sub,mul_pow,norm_sub_sq_real,inner_smul_right,norm_smul,mul_pow,
          Real.norm_eq_abs,sq_abs,hdy]
        field_simp
        ring
      have hn : 0 ≤ ‖y - (x₀ + t • v)‖ * (d y)⁻¹ := by have := pd y; positivity
      have hs : (∑ i, slope χ i y * ((y - x₀) i * (d y)⁻¹^3)) -
          t * ∑ i, slope χ i y * (v i * (d y)⁻¹^3) =
          (∑ i, slope χ i y * (y - (x₀ + t • v)) i) * (d y)⁻¹^3 := by
        rw [mul_sum,sum_mul,← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
        ring
      rw [he,power_half hn,power_three hn,hs,mul_inv,inv_inv]
      have h3 : (d y)⁻¹ * d y = 1 := inv_mul_cancel₀ (pd y).ne'
      linear_combination ((Δ (χ : Space → ℝ)) y * ‖y - (x₀ + t • v)‖⁻¹) * h3 -
        2 * ((∑ i, slope χ i y * (y - (x₀ + t • v)) i) * ‖y - (x₀ + t • v)‖⁻¹^3) *
          ((d y)⁻¹^2 * d y^2 + (d y)⁻¹ * d y + 1) * h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
