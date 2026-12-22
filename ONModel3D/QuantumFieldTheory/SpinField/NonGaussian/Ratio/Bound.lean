module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Strict
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! A quantitative version for the real limsup. The fourth mixed moment
is nonnegative for nonnegative windows, and each Wick pairing is at most
the product of the four individual norms by Cauchy–Schwarz. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}
  {a : ℕ → Spacing} {μ : FieldLaw 2} {e : SpinSpace 2} {f : Fin 4 → RealTest}

theorem wickSum_le_three {C : Fin 4 → Fin 4 → ℝ} {s : Fin 4 → ℝ}
    (h : ∀ i j, |C i j| ≤ s i * s j) :
    wickSum C ≤ 3 * ∏ i, s i := by
  have hp (i j k m : Fin 4) : C i j * C k m ≤ s i * s j * (s k * s m) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (h i j) (h k m) (abs_nonneg _) ((abs_nonneg _).trans (h i j))
  rw [Fin.prod_univ_four, wickSum]
  linarith only [hp 0 1 2 3, hp 0 2 1 3, hp 0 3 1 2]

/-- This inequality is valid before division, including when some of
the tests vanish on the sampled lattice. -/
theorem neg_fourthCumulant_le (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (hF : IsLatticeField (varianceUnit ν hp.twoPoint_nonneg) F) (b : Spacing)
    (he : ‖e‖ = 1) (hf : IsQuartet f) :
    -fourthCumulant (ν.map (F b)) e f ≤ 3 * normProduct (ν.map (F b)) e f := by
  let g := fun i => directionalTest e (f i)
  have hm : 0 ≤ mixedMoment (ν.map (F b)) g :=
    mixedMoment_projection_nonneg hs hp hF b he (f := f) (fun _ _ => rfl) (fun i => (hf i).2)
  have hi (i : Fin 4) : Integrable (fun ω => (ω (g i))^2) (ν.map (F b)).toMeasure :=
    hF.integrable ν b ((continuous_eval_const (g i)).pow 2)
  dsimp only [fourthCumulant, normProduct]
  rw [neg_sub]
  exact (sub_le_self _ hm).trans (wickSum_le_three fun i j =>
    OrderedPhase.Wick.abs_integral_mul_le_sqrt (hi i) (hi j))

theorem eventually_neg_fourthCumulant_le (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (hF : IsNormalized ν F) (he : ‖e‖ = 1) (hf : IsQuartet f) :
    ∀ᶠ b in (atBot : Filter Spacing),
      -fourthCumulant (ν.map (F b)) e f ≤ 3 * normProduct (ν.map (F b)) e f := by
  filter_upwards [eventually_eq_latticeField hp.twoPoint_nonneg hF] with b hb
  rw [hb]
  exact neg_fourthCumulant_le hs hp (isLatticeField _) b he hf

theorem eventually_deficit_le_three (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (hF : IsNormalized ν F) (he : ‖e‖ = 1) (hf : IsQuartet f) :
    ∀ᶠ b in (atBot : Filter Spacing), deficit (ν.map (F b)) e f ≤ 3 := by
  filter_upwards [eventually_neg_fourthCumulant_le hs hp hF he hf] with b hb
  exact neg_div_le_three (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hb

/-- In particular the extended limsup is finite. -/
theorem limsup_deficit_le_three (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (hF : IsNormalized ν F) (he : ‖e‖ = 1) (hf : IsQuartet f) :
    limsup (fun b => (deficit (ν.map (F b)) e f : EReal)) atBot ≤ 3 := by
  refine limsup_le_of_le ⟨⊥, fun _ _ => bot_le⟩ ?_
  filter_upwards [eventually_deficit_le_three hs hp hF he hf] with b hb
  exact EReal.coe_le_coe hb

/-- The quantitative bound also removes the need for an independent
nondegeneracy hypothesis when deriving the limit for this quartet. -/
theorem real_limsup_bounds (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (hF : IsNormalized ν F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (he : ‖e‖ = 1) (hf : IsQuartet f) (hκ : fourthCumulant μ e f < 0) :
    0 < normProduct μ e f ∧ 0 < deficit μ e f ∧
    Tendsto (fun j => deficit (ν.map (F (a j))) e f) atTop (𝓝 (deficit μ e f)) ∧
    deficit μ e f ≤ limsup (fun b => deficit (ν.map (F b)) e f) atBot ∧
    limsup (fun b => deficit (ν.map (F b)) e f) atBot ≤ 3 := by
  have ht := tendsto_atBot_of_vanishing ha
  obtain ⟨hd, hr, hlim⟩ := pos_and_tendsto_neg_div
    (tendsto_fourthCumulant hl e f) (tendsto_normProduct hl e f)
    (ht.eventually (eventually_neg_fourthCumulant_le hs hp hF he hf)) hκ
  exact ⟨hd, hr, hlim, limsup_bounds ht (u := fun b => deficit (ν.map (F b)) e f)
    hlim (eventually_deficit_le_three hs hp hF he hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
end
