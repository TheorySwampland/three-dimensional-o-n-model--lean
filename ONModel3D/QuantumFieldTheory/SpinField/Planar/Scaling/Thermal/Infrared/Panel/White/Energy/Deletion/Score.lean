module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Walsh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A direct quadratic-utility comparison with the complete old sign table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial
open scoped BigOperators
local notation "Ω" => SpinConfiguration 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W L : Finset Site}
    {x : ι → Ω → ℝ} {B : Finset ι → ℝ}

omit [DecidableEq ι] in
private theorem density_test (hx : ∀ i, Test (x i) 1) (a : ι → Bool) :
    Test (fun σ => Walsh.density (fun i => x i σ) a) 1 := by
  have hsign (i : ι) : |Relay.sign (a i)| = 1 := by cases a i <;> simp [Relay.sign]
  apply product_test (S := univ)
  intro i
  refine ⟨(measurable_const.add (measurable_const.mul (hx i).1)).div_const _, fun σ => ?_⟩
  have he : |Relay.sign (a i) * x i σ| ≤ 1 := by simpa [abs_mul, hsign i] using (hx i).2 σ
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2]

private theorem coefficient_test {u : (ι → Bool) → Ω → ℝ} {A : ℝ}
    (hu : ∀ a, Test (u a) A) (S : Finset ι) :
    Test (fun σ => Walsh.coefficient (u · σ) S) A := by
  have h (a : ι → Bool) : |Walsh.character S a| = 1 := by
    rw [Walsh.character, abs_prod]
    have ha (i : ι) : |Relay.sign (a i)| = 1 := by cases a i <;> simp [Relay.sign]
    simp only [ha, prod_const_one]
  simp only [Walsh.coefficient, Fintype.expect_eq_sum_div_card]
  refine ⟨(Finset.measurable_sum _ fun a _ => measurable_const.mul (hu a).1).div_const _, fun σ => ?_⟩
  have hc : 0 < (Fintype.card (ι → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc
    _ ≤ ∑ a, |Walsh.character S a * u a σ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ι → Bool, A := by
      exact sum_le_sum fun a _ => by simpa [abs_mul, h a] using (hu a).2 σ
    _ = _ := by simp [mul_comm]

private theorem density_pair (v : ι → ℝ) (u : (ι → Bool) → ℝ) :
    (∑ a, Walsh.density v a * u a) =
      ∑ S : Finset ι, (∏ i ∈ S, v i) * Walsh.coefficient u S := by
  calc
    _ = (∑ a, ∑ S : Finset ι, (Walsh.character S a * ∏ i ∈ S, v i) * u a) /
        (Fintype.card (ι → Bool) : ℝ) := by
      simp_rw [Walsh.density_expand, div_mul_eq_mul_div, sum_mul, sum_div]
    _ = _ := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun S _ => ?_
      rw [Walsh.coefficient, Fintype.expect_eq_sum_div_card, ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring

omit [IsFiniteMeasure μ] in
private theorem average_integral {u : (ι → Bool) → Ω → ℝ}
    (hu : ∀ a, Integrable (u a) μ) :
    (∫ σ, 𝔼 a, u a σ ∂μ) = 𝔼 a, ∫ σ, u a σ ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun a _ => hu a]

theorem score {f : Ω → ℝ} (hf : Test f 1) (hfW : DependsOn f (W : Set Site))
    (hLW : L ⊆ W) (hx : ∀ i, Test (x i) 1) (hB : MomentBound μ W x B)
    (q : (ι → Bool) → Ω → ℝ) (hq : ∀ a, Test (q a) 1)
    (hqL : ∀ a, DependsOn (q a) (L : Set Site)) :
    (∑ a, ∫ σ, Walsh.density (fun i => x i σ) a *
        (2 * f σ * q a σ - q a σ ^ 2) ∂μ) - benefit μ L f ≤
      9 * μ.real Set.univ * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S ^ 2 := by
  let z := predict μ L f
  let g : Ω → ℝ := fun σ => f σ - z σ
  let r : (ι → Bool) → Ω → ℝ := fun a σ => q a σ - z σ
  let u : (ι → Bool) → Ω → ℝ := fun a σ => 2 * g σ * r a σ - r a σ ^ 2
  let c : Finset ι → Ω → ℝ := fun S σ => Walsh.coefficient (u · σ) S
  let d : (ι → Bool) → Ω → ℝ := fun a σ => Walsh.density (fun i => x i σ) a
  let p : Finset ι → Ω → ℝ := fun S σ => ∏ i ∈ S, x i σ
  let T : Finset (Finset ι) := univ.erase ∅
  have hz := predict_test μ L hf
  have hg : Test g 2 := difference hf hz
  have hr (a : ι → Bool) : Test (r a) 2 := difference (hq a) hz
  have hrL (a : ι → Bool) : DependsOn (r a) (L : Set Site) :=
    fun _ _ he => congrArg₂ (· - ·) (hqL a he) (predict_local μ L f he)
  have hd (a : ι → Bool) : Test (d a) 1 := density_test hx a
  have hp (S : Finset ι) : Test (p S) 1 := product_test hx S
  have h6 (a : ι → Bool) (σ : Ω) : |u a σ| ≤ 6 * |r a σ| := by
    have he : u a σ = (2 * g σ - r a σ) * r a σ := by dsimp [u]; ring
    rw [he, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hg.2 σ, (hr a).2 σ]
  have hu (a : ι → Bool) : Test (u a) 12 :=
    ⟨((measurable_const.mul hg.1).mul (hr a).1).sub ((hr a).1.pow_const 2),
      fun σ => (h6 a σ).trans (by linarith only [(hr a).2 σ])⟩
  have hc (S : Finset ι) : Test (c S) 12 := coefficient_test hu S
  have hcW (S : Finset ι) : DependsOn (c S) (W : Set Site) := by
    intro σ τ he
    have heL : ∀ i ∈ L, σ i = τ i := fun i hi => he i (hLW hi)
    have hge : g σ = g τ := congrArg₂ (· - ·) (hfW he) (predict_local μ L f heL)
    have hue : (u · σ) = (u · τ) := by
      funext a
      dsimp only [u]
      rw [hge, hrL a heL]
    exact congrArg (fun v => Walsh.coefficient v S) hue
  have hcross (a : ι → Bool) : (∫ σ, g σ * r a σ ∂μ) = 0 := by
    change (∫ σ, (f σ - z σ) * r a σ ∂μ) = 0
    simp only [sub_mul]
    rw [integral_sub ((hf.mul (hr a)).integrable μ) ((hz.mul (hr a)).integrable μ),
      pair μ hf (hr a) (hrL a), sub_self]
  have hsquare (a : ι → Bool) : Integrable (fun σ => r a σ ^ 2) μ := by
    simpa only [pow_two] using ((hr a).mul (hr a)).integrable μ
  have hconst : (∫ σ, c ∅ σ ∂μ) = -(∫ σ, 𝔼 a, r a σ ^ 2 ∂μ) := by
    change (∫ σ, Walsh.coefficient (u · σ) ∅ ∂μ) = _
    simp only [Walsh.coefficient, Walsh.character, prod_empty, one_mul]
    rw [average_integral (fun a => (hu a).integrable μ), average_integral hsquare,
      ← expect_neg_distrib]
    refine expect_congr rfl fun a _ => ?_
    change (∫ σ, 2 * g σ * r a σ - r a σ ^ 2 ∂μ) = _
    simp_rw [mul_assoc (2 : ℝ)]
    rw [integral_sub (((hg.mul (hr a)).integrable μ).const_mul _) (hsquare a),
      integral_const_mul, hcross, mul_zero, zero_sub]
  have habs (S : Finset ι) : Integrable (fun σ => B S * |c S σ|) μ :=
    (((hc S).integrable μ).abs).const_mul _
  have hR : Integrable (fun σ => 𝔼 a, r a σ ^ 2) μ := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun a _ => hsquare a).div_const _
  have hyoung : (∫ σ, ∑ S ∈ T, B S * |c S σ| ∂μ) ≤
      (∫ σ, 𝔼 a, r a σ ^ 2 ∂μ) + 9 * μ.real Set.univ * ∑ S ∈ T, B S ^ 2 := by
    have h := integral_mono (integrable_finsetSum T fun S _ => habs S)
      (hR.add (integrable_const (9 * ∑ S ∈ T, B S ^ 2)))
      fun σ => Walsh.young (u · σ) (r · σ) B (fun a => h6 a σ)
    change (∫ σ, ∑ S ∈ T, B S * |c S σ| ∂μ) ≤
      (∫ σ, (𝔼 a, r a σ ^ 2) + 9 * ∑ S ∈ T, B S ^ 2 ∂μ) at h
    rw [integral_add hR (integrable_const _), integral_const, smul_eq_mul] at h
    convert h using 1
    ring
  have hdiff :
      (∑ a, ∫ σ, d a σ * (2 * f σ * q a σ - q a σ ^ 2) ∂μ) -
          benefit μ L f = ∫ σ, ∑ a, d a σ * u a σ ∂μ := by
    have hutility {v : Ω → ℝ} (hv : Test v 1) :
        Test (fun σ => 2 * f σ * v σ - v σ ^ 2) 3 := by
      refine ⟨((measurable_const.mul hf.1).mul hv.1).sub (hv.1.pow_const 2), fun σ => ?_⟩
      have h := ((hf.mul hv).mul (⟨measurable_const, by simp⟩ : Test (fun _ : Ω => (2 : ℝ)) 2)).2 σ
      have hv2 := (hv.mul hv).2 σ
      have he : 2 * f σ * v σ = (f σ * v σ) * 2 := by ring
      exact (abs_sub _ _).trans (by rw [he, pow_two]; linarith only [h, hv2])
    have hi (a : ι → Bool) :
        Integrable (fun σ => d a σ * (2 * f σ * q a σ - q a σ ^ 2)) μ :=
      ((hd a).mul (hutility (hq a))).integrable μ
    rw [← integral_finsetSum _ (fun a _ => hi a), ← utility_self μ L hf, utility,
      ← integral_sub (integrable_finsetSum _ fun a _ => hi a) ((hutility hz).integrable μ)]
    apply integral_congr_ae
    refine ae_of_all _ fun σ => ?_
    have he (a : ι → Bool) :
        u a σ = (2 * f σ * q a σ - q a σ ^ 2) - (2 * f σ * z σ - z σ ^ 2) := by
      dsimp only [u, r, g]
      ring
    simp_rw [he, mul_sub, sum_sub_distrib, ← sum_mul, show (∑ a, d a σ) = 1 from Walsh.density_sum _,
      one_mul]
    rfl
  rw [hdiff]
  have he (σ : Ω) : (∑ a, d a σ * u a σ) = ∑ S : Finset ι, p S σ * c S σ :=
    density_pair _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun S _ => ((hp S).mul (hc S)).integrable μ),
    ← sum_erase_add _ _ (mem_univ (∅ : Finset ι))]
  have hzero : (∫ σ, p ∅ σ * c ∅ σ ∂μ) = -(∫ σ, 𝔼 a, r a σ ^ 2 ∂μ) := by
    simpa only [p, prod_empty, one_mul] using hconst
  rw [hzero]
  change (∑ S ∈ T, ∫ σ, p S σ * c S σ ∂μ) + _ ≤ _
  calc
    _ ≤ (∑ S ∈ T, B S * ∫ σ, |c S σ| ∂μ) + -(∫ σ, 𝔼 a, r a σ ^ 2 ∂μ) := by
      refine add_le_add ?_ le_rfl
      refine sum_le_sum fun S hS => ?_
      exact (le_abs_self _).trans (hB.signed hx S
        (ne_empty_iff_nonempty.mp (ne_of_mem_erase hS)) (hc S) (hcW S))
    _ ≤ _ := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum T (fun S _ => habs S)]
      linarith only [hyoung]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion
end
