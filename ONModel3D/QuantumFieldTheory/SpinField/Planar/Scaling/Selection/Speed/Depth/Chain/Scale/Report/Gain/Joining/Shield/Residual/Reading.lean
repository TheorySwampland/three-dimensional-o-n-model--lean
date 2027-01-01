module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Observation

/-! The fine test and its free mean are the two marginals of a single signed law. The unpriced mean sums over all words before any local prices are inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset hiding expect
open scoped Classical
open MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive weight)
open Reflect.Readout (expect)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {p : Experiment.PricesAt B m L.leaf}
open Critical
open Experiment.Reading (regroup)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (K : Rules B m)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)
local notation "M₀" => L.grow (k+1)

open Shield.Zoom (signedMass signed_trial)

def fieldTest (H : Word B m → Law B) (A : Finset L.Index)
    (f : (↥A → B) → ℝ) (ω : Field 2) :=
  (Law.array (signals P L H A ω)).mean f

include a in
theorem integrable_test (hl : L.Separate) {A : Finset L.Index}
    {f : (↥A → B) → ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 1) :
    Integrable (fieldTest P ρ.kernel A f) μ.toMeasure := by
  have h : Measurable (fieldTest P ρ.kernel A f) :=
    Finset.measurable_fun_sum _ fun x _ => (Finset.measurable_fun_prod _ fun i _ =>
      signal_measurable P L hl a i.val (x i)).mul_const _
  refine (integrable_const (μ := μ.toMeasure) (1:ℝ)).mono' h.aestronglyMeasurable
    (.of_forall fun ω => ?_)
  let q := Law.array (signals P L ρ.kernel A ω)
  change ‖q.mean f‖ ≤ 1
  rw [Real.norm_of_nonneg (q.mean_nonneg fun x => (hf x).1)]
  exact q.mean_le fun x => (hf x).2

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem free_marginal {A : Finset L.Index} {H : Word B m → Law B}
    (f : (↥A → B) → ℝ) (hv : Integrable (fieldTest P H A f) μ.toMeasure)
    {C : Type} [Fintype C] (d : Reference.Sensor (Field 2) C) (Z : Finset Site) :
    ∑ w, signedMass d μ Z (fieldTest P H A f) w = Stationary.mean P μ H A f := by
  have he := signed_trial d (V := Z) hv (fun _ => 1)
  simpa only [Law.mean_const,one_mul,mul_one,fieldTest,Stationary.mean] using he.symm

def trialLaw (T : Tilt (Word B m)) (hl : L.Separate)
    (A : Finset (M₀).Index) (f : (↥A → B) → ℝ) :=
  signedMass (daughters P a (L.grow_separate hl _) hz) μ T.zone (fieldTest P ρ.kernel A f)

open Translation.Attach (sheet)

theorem external_ratio (hl : L.Separate)
    (hm : Marginal L k ρ.kernel (entries ((regroup P m).draw μ) (M₀).leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (entries T.base L.leaf) (fun z => topRule ρ.kernel K z.val))
    (hv : T.zone ⊆ L.leaf) (ht : Positive T t)
    (h : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (D : Finset ↥L.leaf) {A : Finset (M₀).Index}
    (f : (↥A → B) → ℝ) (hf : ∀ z, f z ∈ Set.Icc 0 1) :
    external P μ ρ.kernel p hz D A f =
      ((∑ w, (trialLaw P μ a hz T hl A f w:ℂ) * sheet T t (retained T D) w) / T.partition t).re := by
  have h₁ := integrable_test P μ a (L.grow_separate hl _) hf
  have h₂ := exterior_sum P μ a (L.grow_separate hl _) hz hv ht h D h₁
  rw [trialLaw,← h₂,external,deep_pressure P μ a K hz hl hm hv ht h,
    ← full_pressure ht,← Complex.ofReal_div,Complex.ofReal_re]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
