module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-site differences of the logarithmic weights and of posterior
means. The logarithm of the probability of a word differs from the mean
of the inner logarithmic integral by a function which almost does not
see a central letter. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Function MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

/-- Vectors which do not read the letter at i have no difference there. -/
theorem difference_frozen {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {p : Letters A} {N : ℕ} {f : Word A N → ℝ} {i : Site} (a : A)
    (hf : ∀ w : Site → A, f ((box N).restrict (update w i a)) = f ((box N).restrict w)) :
    Layer.difference p i ((Hilbert.tests p).expand (box N) f) = 0 := by
  let S := (box N).erase i
  let g (y : ↥S → A) : ℝ := f ((box N).restrict fun j => if h : j ∈ S then y ⟨j,h⟩ else a)
  have he : (Hilbert.tests p).expand (box N) f = (Hilbert.tests p).expand S g := by
    refine Lp.ext ?_
    refine (Meet.Terminal.evaluate_word p (box N) f).trans
      (.trans (.of_forall fun w => ?_) (Meet.Terminal.evaluate_word p S g).symm)
    refine (hf w).symm.trans (congrArg f (funext fun j => ?_))
    change update w i a j.val = if h : j.val ∈ S then w j.val else a
    by_cases hj : j.val = i
    · rw [hj,update_self,dite_eq_right (Finset.notMem_erase i _)]
    · rw [update_of_ne hj,dite_eq_left (Finset.mem_erase.mpr ⟨hj,j.property⟩)]
  rw [he]
  exact sub_eq_zero.mpr (LocalTest.condition_expand (Finset.notMem_erase i _) g).symm

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m n N : ℕ} {ν : ProbabilityMeasure Ω} {P : Sensor A 0 L} {κ : ℝ}

private theorem log_distance {κ x y : ℝ} (hκ : 0 < κ) (hx : κ ≤ x) (hy : κ ≤ y) :
    |Real.log x - Real.log y| ≤ κ⁻¹*|x-y| := by
  have h (u v : ℝ) (hu : κ ≤ u) (hv : κ ≤ v) : Real.log u - Real.log v ≤ κ⁻¹*|u-v| := by
    have hv' := hκ.trans_le hv
    have hu' := hκ.trans_le hu
    rw [← Real.log_div hu'.ne' hv'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu' hv')).trans ?_
    have h₁ : u/v-1 = v⁻¹*(u-v) := by field_simp
    rw [h₁]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr hv').le).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hκ hv) (abs_nonneg _))
  refine abs_sub_le_iff.mpr ⟨h x y hx hy,?_⟩
  rw [abs_sub_comm]
  exact h y x hy hx

/-- The mean distance of the integrated ratio from the ratio of the two words. -/
@[expose] def drift (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) (N : ℕ) (V : Finset Site) (i : Site)
    (a : A) (w : Site → A) : ℝ :=
  ∫ σ, |seen P V i a w σ - P.mass ν ((box N).restrict (update w i a)) /
    P.mass ν ((box N).restrict w)| ∂P.posterior ν N ((box N).restrict w)

omit [Nonempty A] in
theorem swap_ratio (hν : IsFreeBoundaryState betaChi ν) (hκ : 0 < κ) (hP : Floor P κ) (w : Site → A)
    {i : Site} (a : A) {V : Finset Site} (hi : i ∈ V) (hV : V ⊆ box N) :
    P.mass ν ((box N).restrict (update w i a)) / P.mass ν ((box N).restrict w) =
      ∫ σ, seen P V i a w σ ∂P.posterior ν N ((box N).restrict w) := by
  have h₁ := posterior_swap P ν w a (hV hi) (fun _ => 1)
  have h₂ := posterior_seen hν hκ hP w a hi hV (F := fun _ => 1) (B := 1)
    ⟨measurable_const,fun _ => abs_one.le⟩ fun _ _ _ => rfl
  simp only [mul_one] at h₁ h₂
  rw [integral_const,probReal_univ,one_smul,mul_one,h₂] at h₁
  rw [h₁,mul_div_cancel_left₀ _ (P.mass_pos ν _).ne']

omit [Nonempty A] in
/-- Compare the two means of a function of the outer spins. -/
theorem swap_difference (hν : IsFreeBoundaryState betaChi ν) (hκ : 0 < κ)
    (hP : Floor P κ) (w : Site → A) {i : Site} (a : A) {V : Finset Site} (hi : i ∈ V)
    (hV : V ⊆ box N) {Φ : (Site → A) → Ω → ℝ} {B c : ℝ} (hΦ : ∀ w, Test (Φ w) B)
    (hΦ' : ∀ w σ τ, (∀ x ∉ region 0 L V, σ x = τ x) → Φ w σ = Φ w τ) (hc : |c| ≤ 1)
    (hs : ∀ σ, Φ (update w i a) σ - Φ w σ = c*(load P (update w i a) V σ - load P w V σ)) :
    |(c*Real.log (P.mass ν ((box N).restrict (update w i a))) -
        ∫ σ, Φ (update w i a) σ ∂P.posterior ν N ((box N).restrict (update w i a))) -
      (c*Real.log (P.mass ν ((box N).restrict w)) -
        ∫ σ, Φ w σ ∂P.posterior ν N ((box N).restrict w))| ≤ κ⁻¹*(1+B)*drift P ν N V i a w := by
  let μ := P.posterior ν N ((box N).restrict w)
  let g := seen P V i a w
  let x := P.mass ν ((box N).restrict (update w i a)) / P.mass ν ((box N).restrict w)
  have hx : x = ∫ σ, g σ ∂μ := swap_ratio hν hκ hP w a hi hV
  have hg (σ : Ω) := seen_bounds hκ hP w a hi σ
  have hgt : Test g κ⁻¹ := ⟨measurable_seen P V i a w,fun σ => by
    rw [abs_of_pos (hκ.trans_le (hg σ).1)]
    exact (hg σ).2⟩
  have hxκ : κ ≤ x := by
    rw [hx]
    refine le_trans (by rw [integral_const,probReal_univ,one_smul]) (integral_mono
      (integrable_const κ) (hgt.integrable μ) fun σ => (hg σ).1)
  have hx₀ := hκ.trans_le hxκ
  have hB : 0 ≤ B := (abs_nonneg _).trans ((hΦ w).2 (Stress.Fixed.exterior 0))
  let Ψ := Φ (update w i a)
  have h₁ : (∫ σ, Ψ σ ∂P.posterior ν N ((box N).restrict (update w i a))) =
      x⁻¹*∫ σ, g σ*Ψ σ ∂μ := by
    have h := posterior_swap P ν w a (hV hi) Ψ
    rw [posterior_seen hν hκ hP w a hi hV (hΦ _) (hΦ' _)] at h
    have hp := (P.mass_pos ν ((box N).restrict w)).ne'
    have hp' := (P.mass_pos ν ((box N).restrict (update w i a))).ne'
    refine mul_left_cancel₀ hp' (h.trans ?_)
    unfold x
    field_simp
    rfl
  have hdi : Integrable (fun σ => |g σ - x|) μ := ((hgt.integrable μ).sub (integrable_const x)).abs
  have hd : drift P ν N V i a w = ∫ σ, |g σ - x| ∂μ := rfl
  have hz : 0 ≤ drift P ν N V i a w := integral_nonneg fun σ => abs_nonneg _
  have h₂ : |(∫ σ, g σ*Ψ σ ∂μ) - x*∫ σ, Ψ σ ∂μ| ≤ B*drift P ν N V i a w := by
    rw [← integral_const_mul,← integral_sub ((hgt.mul (hΦ _)).integrable μ)
      (((hΦ _).integrable μ).const_mul x),hd,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (((hgt.mul (hΦ _)).integrable μ).sub
      (((hΦ _).integrable μ).const_mul x)).abs (hdi.const_mul B) fun σ => ?_)
    change |g σ*Ψ σ - x*Ψ σ| ≤ B*|g σ - x|
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hΦ _).2 σ) (abs_nonneg _)
  have hlog (σ : Ω) : load P (update w i a) V σ - load P w V σ = Real.log (g σ) := (Real.log_exp _).symm
  have hli : Integrable (fun σ => Real.log (g σ)) μ := by
    refine Integrable.of_bound hgt.1.log.aestronglyMeasurable (Real.log κ⁻¹) (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,abs_le,Real.log_inv,neg_neg]
    exact ⟨Real.log_le_log hκ (hg σ).1,
      (Real.log_le_log (hκ.trans_le (hg σ).1) (hg σ).2).trans_eq (Real.log_inv _)⟩
  have h₃ : |Real.log x - ∫ σ, Real.log (g σ) ∂μ| ≤ κ⁻¹*drift P ν N V i a w := by
    have he : Real.log x - (∫ σ, Real.log (g σ) ∂μ) = ∫ σ, (Real.log x - Real.log (g σ)) ∂μ := by
      rw [integral_sub (integrable_const _) hli,integral_const,probReal_univ,one_smul]
    rw [he,hd,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((integrable_const _).sub hli).abs
      (hdi.const_mul _) fun σ => ?_)
    refine (log_distance hκ hxκ (hg σ).1).trans_eq ?_
    rw [abs_sub_comm]
  have h₄ : (∫ σ, Ψ σ ∂μ) - (∫ σ, Φ w σ ∂μ) = c*∫ σ, Real.log (g σ) ∂μ := by
    rw [← integral_sub ((hΦ _).integrable μ) ((hΦ w).integrable μ),← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by dsimp only; rw [hs σ,hlog])
  have h₅ : Real.log x = Real.log (P.mass ν ((box N).restrict (update w i a))) -
      Real.log (P.mass ν ((box N).restrict w)) :=
    Real.log_div (P.mass_pos ν _).ne' (P.mass_pos ν _).ne'
  rw [h₁]
  have h₆ : (c*Real.log (P.mass ν ((box N).restrict (update w i a))) - x⁻¹*∫ σ, g σ*Ψ σ ∂μ) -
      (c*Real.log (P.mass ν ((box N).restrict w)) - ∫ σ, Φ w σ ∂μ) =
      c*(Real.log x - ∫ σ, Real.log (g σ) ∂μ) -
        x⁻¹*((∫ σ, g σ*Ψ σ ∂μ) - x*∫ σ, Ψ σ ∂μ) := by
    have h₇ : x⁻¹*(x*∫ σ, Ψ σ ∂μ) = ∫ σ, Ψ σ ∂μ := inv_mul_cancel_left₀ hx₀.ne' _
    rw [mul_sub x⁻¹,h₇,h₅]
    linear_combination -h₄
  rw [h₆]
  have h₈ : |c*(Real.log x - ∫ σ, Real.log (g σ) ∂μ)| ≤ κ⁻¹*drift P ν N V i a w := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h₃
  have h₉ : |x⁻¹*((∫ σ, g σ*Ψ σ ∂μ) - x*∫ σ, Ψ σ ∂μ)| ≤ κ⁻¹*(B*drift P ν N V i a w) := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hx₀)]
    exact mul_le_mul (inv_anti₀ hκ hxκ) h₂ (abs_nonneg _) (inv_pos.mpr hκ).le
  exact ((abs_sub _ _).trans (add_le_add h₈ h₉)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
