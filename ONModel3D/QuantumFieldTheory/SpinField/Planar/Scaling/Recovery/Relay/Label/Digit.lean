module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Definition
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The finite labelled redraw is the conditional average on the
sigma algebra of the discrete label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory
open Scaling.Equator.Contact.Outer.Redraw (fiber mass weighted mean mem_fiber mass_smul_mean)
open Recovery.Block.Variation (cell)

variable {Ω Q : Type} [m : MeasurableSpace Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [Fintype Q]
    {μ : Measure Ω} [IsFiniteMeasure μ] {r : Ω → Q}

theorem finite_integral (hr : Measurable r) (f : Q → ℝ) :
    (∫ ω, f (r ω) ∂μ) = ∑ x, μ.real (cell r x) • f x := by
  have hMf : Measurable f := measurable_of_countable f
  have hf : Integrable f (μ.map r) :=
    integrable_bound hMf (.of_forall fun x => single_le_sum (fun y _ => abs_nonneg (f y)) (mem_univ x))
  rw [← integral_map hr.aemeasurable hMf.aestronglyMeasurable,integral_fintype hf]
  apply sum_congr rfl
  intro x _
  rw [measureReal_def,Measure.map_apply hr (measurableSet_singleton _)]
  rfl

variable {K : Type} [mK : MeasurableSpace K] [MeasurableSingletonClass K] [DecidableEq K]

private theorem finite_restricted (hr : Measurable r) (a : Q → K) (f : Q → ℝ) (k : K) :
    (∫ ω in cell (a ∘ r) k, f (r ω) ∂μ) =
      weighted a (fun x => μ.real (cell r x)) f k := by
  have ha : Measurable a := measurable_of_countable a
  have hk : MeasurableSet (cell (a ∘ r) k) := (ha.comp hr) (measurableSet_singleton k)
  rw [← integral_indicator hk]
  let F (x : Q) := (cell a k).indicator f x
  change (∫ ω, F (r ω) ∂μ) = _
  rw [finite_integral hr F,weighted,fiber,sum_filter]
  exact sum_congr rfl fun x _ => by
    by_cases hx : a x = k <;> simp [F,cell,hx]

variable [Fintype K]

theorem finite_condExp (hr : Measurable r) (a : Q → K) (f : Q → ℝ) :
    μ[(fun ω => f (r ω)) | mK.comap (a ∘ r)] =ᵐ[μ]
      fun ω => mean a (fun x => μ.real (cell r x)) f (a (r ω)) := by
  let L := mK.comap (a ∘ r)
  let c (k : K) := cell (a ∘ r) k
  let w (x : Q) := μ.real (cell r x)
  let F (ω : Ω) := f (r ω)
  have ha : Measurable[m] (a ∘ r) := (measurable_of_countable a).comp hr
  have hLi (k : K) : MeasurableSet[L] (c k) := ⟨{k},measurableSet_singleton _,rfl⟩
  have hCi (k : K) : MeasurableSet[m] (c k) := ha.comap_le _ (hLi k)
  have hFi : Integrable F μ :=
    integrable_bound (m := m) ((measurable_of_countable f).comp hr) (.of_forall fun x =>
      single_le_sum (fun y _ => abs_nonneg (f y)) (mem_univ (r x)))
  have hmass (k : K) : μ.real (c k) = mass a w k := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,weighted,mass] using
      finite_restricted (m := m) (μ := μ) hr a (fun _ => 1) k
  have hae (k : K) : ∀ᵐ ω ∂μ, μ.real (c k) = 0 → a (r ω) ≠ k := by
    by_cases hzero : μ.real (c k) = 0
    · have hnull : μ (c k) = 0 := by
        by_contra hn
        exact (ENNReal.toReal_pos hn (measure_ne_top _ _)).ne' hzero
      have he : ∀ᵐ ω ∂μ, ω ∉ c k := ae_iff.mpr (by simpa using hnull)
      exact he.mono (fun _ h _ => h)
    · exact .of_forall (fun _ h => (hzero h).elim)
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  let k := a (r ω)
  have hnonzero : μ.real (c k) ≠ 0 := fun h => hω k h rfl
  have hconst : Set.EqOn (μ[F | L]) (fun _ => (μ[F | L]) ω) (c k) := by
    intro x hx
    exact stronglyMeasurable_condExp.factorsThrough (show (a ∘ r) x = (a ∘ r) ω from hx)
  have he := setIntegral_condExp (μ := μ) ha.comap_le hFi (hLi k)
  change (∫ x in c k, (μ[F | L]) x ∂μ) = ∫ x in c k, f (r x) ∂μ at he
  rw [setIntegral_congr_fun (hCi k) hconst, setIntegral_const, finite_restricted (m := m) hr a f k] at he
  change (μ[F | L]) ω = mean a w f k
  apply mul_left_cancel₀ hnonzero
  calc
    μ.real (c k) * (μ[F | L]) ω = weighted a w f k := he
    _ = μ.real (c k) * mean a w f k := by
      rw [hmass]
      exact (mass_smul_mean (f := a) (w := w) (fun _ => measureReal_nonneg) f k).symm

theorem center_finite (hr : Measurable r) (a : Q → K) {f : Q → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    centered (m := m) μ (mK.comap (a ∘ r)) (f ∘ r) =ᵐ[μ]
      fun ω => f (r ω) - mean a (fun x => μ.real (cell r x)) f (a (r ω)) := by
  have ha : Measurable (a ∘ r) := (measurable_of_countable a).comp hr
  have he := centered_ae (μ := μ) ha.comap_le ((measurable_of_countable f).comp hr) (fun ω => hf (r ω))
  filter_upwards [he,finite_condExp (μ := μ) hr a f] with ω hω hq
  exact hω.trans (congrArg (f (r ω) - ·) hq)

variable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V] {g : Ω → V}

theorem digit_left_tv (hr : Measurable r) (hg : Measurable g) (a : Q → K) {d : ℝ}
    (h : ∀ F : V → Q → ℝ, (∀ i x, 0 ≤ F i x ∧ F i x ≤ 1) →
      |∫ ω, centered (m := m) μ (mK.comap (a ∘ r)) (F (g ω) ∘ r) ω ∂μ| ≤ d) :
    let p (x : Q × V) := μ.real (cell r x.1 ∩ cell g x.2)
    (∑ x, |p x - Scaling.Equator.Contact.Outer.Redraw.redrawLeft a
      (fun x => μ.real (cell r x)) p x|) ≤ 2*d := by
  let p (x : Q × V) := μ.real (cell r x.1 ∩ cell g x.2)
  let w (x : Q) := μ.real (cell r x)
  apply left_tv a w p
  intro f hf
  have he (i : V) := center_finite (μ := μ) hr a (f := fun x => f (x,i)) (fun x => hf (x,i))
  have ha : ∀ᵐ ω ∂μ, centered (m := m) μ (mK.comap (a ∘ r)) ((fun x => f (x,g ω)) ∘ r) ω =
      f (r ω,g ω) - mean a w (fun x => f (x,g ω)) (a (r ω)) := by
    filter_upwards [ae_all_iff.mpr he] with ω hω
    exact hω (g ω)
  have ht := h (fun i x => f (x,i)) (fun i x => hf (x,i))
  rw [integral_congr_ae ha, finite_integral (hr.prodMk hg)
    (fun x : Q × V => f x - mean a w (fun y => f (y,x.2)) (a x.1))] at ht
  have hp (x : Q × V) : cell (fun ω => (r ω,g ω)) x = cell r x.1 ∩ cell g x.2 := by
    rcases x with ⟨x,y⟩
    ext ω
    simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,Prod.mk.injEq]
  simpa only [hp,smul_eq_mul,p] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
