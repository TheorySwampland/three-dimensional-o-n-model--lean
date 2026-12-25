module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Stair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Expect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Cell

/-! The Cauchy inequality for one mark against a mixture of the laws of the stair. The marks
have the weight `‖y‖`, the inverse of the leg to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b x : Space} {κ δ : ℝ} {n R : ℕ} {p : Fin n → ℝ}

/-- The density of a law of the stair. -/
def shellDensity (q₀ : Space) (κ δ : ℝ) (k : ℕ) (y : Space) : ℝ :=
  (rung κ δ k)⁻¹ ^ 3 * grain ((rung κ δ k)⁻¹ • (y - if k = 0 then q₀ else 0))

theorem shell_density (h : Steps q₀ b κ δ) (k : ℕ) (F : Space → ℝ) :
    ∫ y, F y ∂shellLaw q₀ κ δ k = ∫ y, shellDensity q₀ κ δ k y * F y :=
  dust_density _ (h.rung_pos k) F

theorem shell_bound (h : Steps q₀ b κ δ) (k : ℕ) :
    ∀ᵐ y ∂shellLaw q₀ κ δ k, ‖y‖ ≤ 2 * ‖q₀‖ := by
  have h1 := dust_shell (if k = 0 then q₀ else 0) (h.rung_pos k)
  have h2 := h.rung_anti (Nat.zero_le k)
  have h3 : rung κ δ 0 = κ := by simp [rung]
  rw [h3] at h2
  unfold shellLaw
  refine h1.mono fun y hy => ?_
  have h4 : ‖if k = 0 then q₀ else (0:Space)‖ ≤ ‖q₀‖ := by split_ifs <;> simp
  linarith [norm_le_norm_sub_add y (if k = 0 then q₀ else 0),h.base,h.top]

theorem shellDensity_support (h : Steps q₀ b κ δ) {k : ℕ} {y : Space} (hy : shellDensity q₀ κ δ k y ≠ 0) :
    ‖y‖ ≤ 2 * ‖q₀‖ := by
  have hr := h.rung_pos k
  have h1 := (grain_shell (right_ne_zero_of_mul hy)).2
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr] at h1
  have h2 := h.rung_anti (Nat.zero_le k)
  have h3 : rung κ δ 0 = κ := by simp [rung]
  rw [h3] at h2
  have h4 : ‖if k = 0 then q₀ else (0:Space)‖ ≤ ‖q₀‖ := by split_ifs <;> simp
  linarith [norm_le_norm_sub_add y (if k = 0 then q₀ else 0),h.base,h.top]

theorem shellDensity_nonneg (h : Steps q₀ b κ δ) (k : ℕ) (y : Space) : 0 ≤ shellDensity q₀ κ δ k y := by
  have := h.rung_pos k
  have := grain_nonneg ((rung κ δ k)⁻¹ • (y - if k = 0 then q₀ else 0))
  unfold shellDensity
  positivity

theorem continuous_density (q₀ : Space) (κ δ : ℝ) (k : ℕ) : Continuous (shellDensity q₀ κ δ k) := by
  unfold shellDensity
  exact continuous_const.mul (continuous_grain.comp (by fun_prop))

/-- The density of the mixture with the weight of the leg. -/
def mixed (q₀ : Space) (κ δ : ℝ) (p : Fin n → ℝ) (y : Space) : ℝ :=
  ∑ k : Fin n, p k * (shellDensity q₀ κ δ k y * ‖y‖)

theorem mixed_nonneg (h : Steps q₀ b κ δ) (hp : ∀ k, 0 ≤ p k) (y : Space) :
    0 ≤ mixed q₀ κ δ p y := Finset.sum_nonneg fun k _ =>
  mul_nonneg (hp k) (mul_nonneg (shellDensity_nonneg h k y) (norm_nonneg y))

theorem mixed_support (h : Steps q₀ b κ δ) {y : Space} (hy : mixed q₀ κ δ p y ≠ 0) :
    ‖y‖ ≤ 2 * ‖q₀‖ := by
  obtain ⟨k,-,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact shellDensity_support h (left_ne_zero_of_mul (right_ne_zero_of_mul hk))

private theorem part_integrable (h : Steps q₀ b κ δ) (k : ℕ) :
    Integrable fun y => shellDensity q₀ κ δ k y * ‖y‖ :=
  ((continuous_density q₀ κ δ k).mul continuous_norm).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ‖q₀‖)) fun _ hy =>
      mem_closedBall_zero_iff.mpr (shellDensity_support h (left_ne_zero_of_mul hy)))

theorem mixed_integrable (h : Steps q₀ b κ δ) (p : Fin n → ℝ) : Integrable (mixed q₀ κ δ p) :=
  integrable_finsetSum _ fun k _ => (part_integrable h k).const_mul _

/-- The integral against the mixture. -/
theorem mixed_integral (h : Steps q₀ b κ δ) (p : Fin n → ℝ) {F : Space → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ y, |F y| ≤ B) : ∫ y, mixed q₀ κ δ p y * F y =
      ∑ k : Fin n, p k * ∫ y, ‖y‖ * F y ∂shellLaw q₀ κ δ k := by
  have h1 (k : Fin n) : Integrable fun y => p k * (shellDensity q₀ κ δ k y * ‖y‖) * F y :=
    ((part_integrable h k).const_mul (p k)).mul_bdd (c := B) hF.aestronglyMeasurable
      (.of_forall fun y => hB y)
  simp only [mixed,Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => h1 k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [shell_density h,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

/-- All moments are bounded at a fixed radius. -/
theorem moment_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ a b x y z : Space, |mass i j ν R a b x| ≤ B ∧ |swing i j ν R a b x y| ≤ B ∧
      |cost i j ν R a b x y z| ≤ B := by
  have h1 := Growth.double_pos h hij R
  have h2 := Growth.axial_pos h hij R
  have ht (P M : Multiset Site) := Growth.abs_table_le_one hij ν P M
  let d := double i j ν R
  let g := axial i j ν R
  refine ⟨1 / (d * g) + 2 / (d ^ 2 * g) + 3 / (d ^ 3 * g),by positivity,fun a b x y z => ⟨?_,?_,?_⟩⟩
  · have h3 : |mass i j ν R a b x| ≤ 1 / (d * g) := by
      rw [mass,Growth.triple,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (mul_pos h1 h2)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos h1 h2).le
      linarith [ht {corner R x,corner R x} {corner R a,corner R b},
        abs_nonneg (Growth.table i j ν {corner R a,corner R b} {corner R x,corner R x}),
        ht {corner R a,corner R b} {corner R x,corner R x}]
    have : 0 ≤ 2 / (d ^ 2 * g) + 3 / (d ^ 3 * g) := by positivity
    linarith
  · have h3 : |swing i j ν R a b x y| ≤ 2 / (d ^ 2 * g) := by
      rw [swing,turn,abs_div,abs_of_pos (by positivity : 0 < double i j ν R ^ 2 * axial i j ν R)]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
      linarith [ht {corner R a,corner R x,corner R x} {corner R b,corner R y,corner R y},
        ht {corner R b,corner R x,corner R x} {corner R a,corner R y,corner R y}]
    have : 0 ≤ 1 / (d * g) + 3 / (d ^ 3 * g) := by positivity
    linarith
  · have h3 : |cost i j ν R a b x y z| ≤ 3 / (d ^ 3 * g) := by
      rw [cost,third,abs_div,abs_of_pos (by positivity : 0 < double i j ν R ^ 3 * axial i j ν R)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 8)]
      refine (div_le_self (abs_nonneg _) (by norm_num)).trans ((abs_add_le _ _).trans ?_)
      linarith [abs_add_le (Growth.table i j ν {corner R y,corner R y,corner R z,corner R z}
        {corner R a,corner R b,corner R x,corner R x}) (Growth.table i j ν
          {corner R x,corner R x,corner R z,corner R z} {corner R a,corner R b,corner R y,corner R y}),
        ht {corner R y,corner R y,corner R z,corner R z} {corner R a,corner R b,corner R x,corner R x},
        ht {corner R x,corner R x,corner R z,corner R z} {corner R a,corner R b,corner R y,corner R y},
        ht {corner R x,corner R x,corner R y,corner R y} {corner R a,corner R b,corner R z,corner R z}]
    have : 0 ≤ 1 / (d * g) + 2 / (d ^ 2 * g) := by positivity
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
