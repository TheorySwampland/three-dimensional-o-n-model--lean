module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Law
import Mathlib.Tactic.Ring

/-! The sum of true single-cell increments is the logarithm of
the inner integral. A change of word contributes only its likelihood
ratio on the updated region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sum_increments (P : Sensor A 0 L) (hu : u ≤ R) (t : ℕ) (x : Site → A) (σ : Ω) :
    (∑ i ∈ box u, increment P x (future R u t i) i σ) = load P x (box u) σ := by
  refine Eq.trans ?_ (sum_increment u t (fun T => load P x T σ) (load_empty P x σ)
    (Critical.Cut.box_subset hu))
  exact sum_congr rfl fun i hi => by rw [inter_eq_right.mpr (future_inside R t hi)]; rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem weight_log (P : Sensor A 0 L) (x : Word A R) (σ : Ω) :
    Real.log (P.weight x σ) = ∑ i ∈ box R, Real.log ((P.read σ i).mass (Carrier.extend x i)) := by
  have he : P.weight x σ = chance P (Carrier.extend x) (box R) σ := by
    change (∏ i : ↥(box R), (P.read σ i.val).mass (x i)) = _
    refine Eq.trans ?_ (prod_coe_sort (box R) fun i => (P.read σ i).mass (Carrier.extend x i))
    exact prod_congr rfl fun i _ => by rw [Carrier.extend,dite_eq_left i.property]
  rw [he,chance,Real.log_prod fun i _ => ((P.read σ i).positive _).ne']

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem weight_ratio_log (P : Sensor A 0 L) (hu : u ≤ R) {x z : Word A R}
    (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j) (σ : Ω) :
    Real.log (P.weight x σ / P.weight z σ) =
      ∑ i ∈ box u, (Real.log ((P.read σ i).mass (Carrier.extend x i)) -
        Real.log ((P.read σ i).mass (Carrier.extend z i))) := by
  rw [Real.log_div (P.weight_pos ..).ne' (P.weight_pos ..).ne',weight_log,weight_log,← sum_sub_distrib]
  exact (sum_subset (Critical.Cut.box_subset hu) fun j _ hj => by rw [hx j hj,sub_self]).symm

/-- The score used in the trial, with its suffix and completion law fixed. -/
def score (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t : ℕ) (i : Site) (x : Word A R) : Ω → ℝ :=
  stepScore P (samples ν p P R) t (future R u t i) i x

/-- The exponent that restores the original likelihood after local updates. -/
def contrast (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t : ℕ) (x z : Word A R) (σ : Ω) : ℝ :=
  (∑ i ∈ box u, score ν p P u t i x σ) - load P (Carrier.extend z) (box u) σ

theorem weight_score (h : Reported ν p P κ δ) (hu : u ≤ R) (t : ℕ)
    {x z : Word A R} (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j) (σ : Ω) :
    stageRatio P (samples ν p P R) u t (box u) x z σ * Real.exp (contrast ν p P u t x z σ) =
      P.weight x σ / P.weight z σ := by
  let μ := samples ν p P R
  have ht (i : Site) : stepRatio P μ t (future R u t i) i x z σ ≠ 0 := by
    obtain ⟨_,hb⟩ := stepRatio_bounds h μ t (future R u t i) i
    exact ((hb x z).2 σ).ne'
  apply Real.log_injOn_pos (mul_pos (stageRatio_pos h μ u t (box u) x z σ) (Real.exp_pos _))
    (div_pos (P.weight_pos ..) (P.weight_pos ..))
  rw [Real.log_mul (stageRatio_pos h μ u t (box u) x z σ).ne' (Real.exp_pos _).ne',
    Real.log_exp,weight_ratio_log P hu hx,contrast,← sum_increments P hu t,
    stageRatio,Real.log_prod fun i _ => ht i,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [score,stepScore_eq h]
  ring

theorem draw_exp (h : Reported ν p P κ δ) (hu : u ≤ R) (t : ℕ)
    {x z : Word A R} (hx : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j) :
    (∫ σ, Real.exp (contrast ν p P u t x z σ) ∂draw ν p P u t x z) =
      entries p (box R) x / entries p (box R) z := by
  rw [draw_integral h,← h.mass R x,← h.mass R z,eq_div_iff (P.mass_pos ..).ne',
    mul_comm,P.posterior_mean]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [weight_score h hu t hx,mul_div_cancel₀ _ (P.weight_pos z σ).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
