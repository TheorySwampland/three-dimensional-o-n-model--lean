module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Loss
import Mathlib.Tactic.Linarith

/-! The shortfall of a product of positive densities is bounded
by the sum of the factor errors. Normalization then controls the full
absolute deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

private theorem prod_shortfall {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Finset ι) :
    1 - ∏ i ∈ S, f i ≤ ∑ i ∈ S, |f i - 1| := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,sub_self]
  | insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    rcases le_total 1 (f i) with ha | ha
    · exact (sub_le_sub_left (le_mul_of_one_le_left (prod_nonneg fun j _ => hf j) ha) _).trans
        (ih.trans (le_add_of_nonneg_left (abs_nonneg _)))
    rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    have hs := sum_nonneg (s := S) fun j _ => abs_nonneg (f j - 1)
    linarith only [mul_le_mul_of_nonneg_left ih (hf i),mul_le_of_le_one_left hs ha]

private theorem prod_abs {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Finset ι) :
    |(∏ i ∈ S, f i) - 1| ≤ ((∏ i ∈ S, f i) - 1) + 2 * ∑ i ∈ S, |f i - 1| := by
  have hs := sum_nonneg (s := S) fun j _ => abs_nonneg (f j - 1)
  exact abs_le.mpr ⟨by linarith only [prod_shortfall f hf S],by linarith only [hs]⟩

theorem integrable_observable {F : Ω → ℝ} (h : IsBoundedObservable F)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable F ρ := by
  obtain ⟨hm,B,hB⟩ := h
  exact (show Test F B from ⟨hm,hB⟩).integrable ρ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- Absolute deviation of the same-word trial density. -/
def drawLoss (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t : ℕ) (x : Word A R) : ℝ :=
  ∫ σ, |stageRatio P (samples ν p P R) u t (box u) x x σ - 1| ∂P.posterior ν R x

theorem stage_deviation (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hu : u ≤ R) (t : ℕ) (x : Word A R) :
    drawLoss ν p P u t x ≤ 2 * ∑ i ∈ box u,
      ∫ σ, |stepRatio P (samples ν p P R) t (future R u t i) i x x σ - 1| ∂P.posterior ν R x := by
  let μ := samples ν p P R
  let ρ := P.posterior ν R x
  let f (i : Site) := stepRatio P μ t (future R u t i) i x x
  let g := stageRatio P μ u t (box u) x x
  have hf (i : Site) : Integrable (fun σ => |f i σ - 1|) ρ := by
    obtain ⟨_,hb⟩ := stepRatio_bounds h μ t (future R u t i) i
    exact (((hb x x).1.integrable ρ).sub (integrable_const 1)).abs
  have hg : Integrable g ρ := integrable_observable (stageRatio_bounded h μ u t (box u) x x) _
  have hs := integrable_finsetSum (box u) fun i _ => hf i
  have hi := hg.sub (integrable_const 1)
  refine (integral_mono hi.abs (hi.add (hs.const_mul 2)) fun σ =>
    prod_abs (fun i => f i σ) (fun i => ?_) (box u)).trans_eq ?_
  · obtain ⟨_,hb⟩ := stepRatio_bounds h μ t (future R u t i) i
    exact ((hb x x).2 σ).le
  have he : (∫ σ, g σ ∂ρ) = 1 := stage_mean hν h μ hu (stage_full u t) x x
  rw [integral_add' hi (hs.const_mul 2),integral_sub' hg (integrable_const 1),
    he,integral_const,probReal_univ,one_smul,sub_self,zero_add,integral_const_mul,
    integral_finsetSum _ fun i _ => hf i]

theorem draw_test (h : Reported ν p P κ δ) (u t : ℕ) (x : Word A R) {F : Ω → ℝ}
    {B : ℝ} (hF : Test F B) :
    |(∫ σ, F σ ∂draw ν p P u t x x) - ∫ σ, F σ ∂P.posterior ν R x| ≤
      B * drawLoss ν p P u t x := by
  let μ := samples ν p P R
  let ρ := P.posterior ν R x
  let g := stageRatio P μ u t (box u) x x
  obtain ⟨hm,C,hC⟩ := stageRatio_bounded h μ u t (box u) x x
  have hg : Test g C := ⟨hm,hC⟩
  rw [draw_integral h,← integral_sub ((hg.mul hF).integrable ρ) (hF.integrable ρ),
    drawLoss,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((((hg.integrable ρ).sub (integrable_const 1)).abs).const_mul B)
    (.of_forall fun σ => ?_))
  change |g σ * F σ - F σ| ≤ B * |g σ - 1|
  rw [← sub_one_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hF.2 _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
