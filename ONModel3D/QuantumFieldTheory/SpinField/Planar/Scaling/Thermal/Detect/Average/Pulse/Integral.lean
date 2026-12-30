module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The cost of a single magnetic reading after conditioning on thermal reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Magnetic

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem error_integral (hν : ResamplesWindow β U ν) (X : ℝ)
    (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hs : j.2.1 ⊆ U) (k : ℕ) :
    Integrable (fun p => error (Trial.Magnetic.state β ν X U J D A p) j k) (Magnetic.law ν X A) ∧
      (∫ p, error (Trial.Magnetic.state β ν X U J D A p) j k ∂Magnetic.law ν X A) = error ν j k := by
  let f (σ : Channel.Field) := (4 * ‖Relay.reading j.2.1 j.2.2 σ‖)^(2*(k+1))
  have hf : Continuous f :=
    (continuous_const.mul (Relay.continuous_reading _ _).norm).pow _
  have hu : On U D A (fun p => f p.1.1) := by
    intro p q h _ _
    dsimp only [f]
    rw [Relay.reading_congr (F := j.2.1) (σ := p.1.1) (τ := q.1.1)
      (fun i hi => h i (hs hi)) j.2.2]
  have hm : MeasurePreserving (fun p : Sample => p.1.1) (Magnetic.law ν X A) ν.toMeasure :=
    (White.spin_law X ν).comp (Magnetic.marginal ν X A)
  have hi : Integrable (fun p : Sample => f p.1.1) (Magnetic.law ν X A) :=
    hm.integrable_comp_of_integrable (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨ht,he⟩ := Shell.Fisher.sample_integral X hν hj hd ha
    (hf.measurable.comp measurable_fst.fst) hu hi
  refine ⟨ht,he.trans ?_⟩
  have h := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at h
  exact h.symm

theorem mean_measurable (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) (i : Fin 2) :
    Measurable fun p => mean (Trial.Magnetic.state β ν X U J D A p) x i :=
  (signal_continuous x i).stronglyMeasurable
    |>.integral_kernel (κ := Trial.Magnetic.stateKernel β ν X U J D A) |>.measurable

theorem integrable_difference (ν : Channel.State) (X : ℝ) (U P J : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) (i : Fin 2) :
    Integrable (fun p => (mean (Trial.Magnetic.state β ν X U P D A p) x i -
      mean (Trial.Magnetic.state β ν X U J D A p) x i)^2) (Magnetic.law ν X A) := by
  have hm := ((mean_measurable (β := β) ν X U P D A x i).sub
    (mean_measurable (β := β) ν X U J D A x i)).pow_const 2
  apply Integrable.of_bound hm.aestronglyMeasurable (2^2)
  refine ae_of_all _ fun p => ?_
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (by linarith only [abs_mean (Trial.Magnetic.state β ν X U P D A p) x i,
      abs_mean (Trial.Magnetic.state β ν X U J D A p) x i])) _

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Magnetic

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem cmi (hν : ResamplesWindow β U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hs : j.2.1 ⊆ U) (hn : j ∉ A) (k : ℕ) :
    UniqueCFT.Entropy.cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (fresh {j}) ≤
      24 * error ν j k + 6 * j.2.2^2 *
        ∑ x ∈ j.2.1, (∑ i : Fin 2, ∫ p,
          ((∫ σ, Channel.signal x σ i ∂(Trial.Magnetic.state β ν X U (J ∪ P) D A p).toMeasure) -
            ∫ σ, Channel.signal x σ i ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure)^2 ∂Magnetic.law ν X A) /
          (j.2.1.card:ℝ) := by
  let T := Trial.Magnetic.state β ν X U (J ∪ P) D A
  let S := Trial.Magnetic.state β ν X U J D A
  let f := fun x i p => (mean (T p) x i - mean (S p) x i)^2
  have hi (x i) : Integrable (f x i) (Magnetic.law ν X A) :=
    integrable_difference ν X U (J ∪ P) J D A x i
  have ht (x) : Integrable (fun p => (∑ i, f x i p) / (j.2.1.card:ℝ)) (Magnetic.law ν X A) :=
    (integrable_finsetSum _ fun i _ => hi x i).div_const _
  have hh := integrable_finsetSum j.2.1 fun x _ => ht x
  obtain ⟨he,he'⟩ := error_integral hν X (union_subset hj hp) hd ha hs k
  obtain ⟨hg,hg'⟩ := error_integral hν X hj hd ha hs k
  obtain ⟨hc,hc'⟩ := Trial.Magnetic.cmi_bitCost hν X hp hj hd ha hs hn
  rw [hc']
  refine (integral_mono hc (((he.add hg).const_mul 12).add (hh.const_mul (6 * j.2.2^2)))
    (fun p => bound (T p) (S p) j k
      (Trial.Magnetic.prediction_bound (β := β) ν X U (J ∪ P) D A p j) (Trial.Magnetic.prediction_bound (β := β) ν X U J D A p j))).trans_eq ?_
  refine (integral_add ((he.add hg).const_mul 12) (hh.const_mul (6 * j.2.2^2))).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun x _ => ht x)]
  simp only [Pi.add_apply]
  rw [integral_add he hg,he',hg']
  congr 1
  · ring
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_div,integral_finsetSum _ (fun i _ => hi x i)]
  rfl

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Magnetic
open Scale (windowMass)
open Budget.Geometry (location)

variable {ν μ : Channel.State} {R : ℕ} {N : ℝ} {U V J P : Finset Site}
  {D : Finset White.Tag} {A : Finset Tag} {c o : Site} {l : ℕ}

variable (β) in
def price (μ : Channel.State) (X : ℝ) (U J P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) :=
  6 * ∑ i : Fin 2, ∫ p,
    ((∫ σ, Channel.signal x σ i ∂(Trial.Magnetic.state β μ X U (J ∪ P) D A p).toMeasure) -
      ∫ σ, Channel.signal x σ i ∂(Trial.Magnetic.state β μ X U J D A p).toMeasure)^2 ∂Magnetic.law μ X A

theorem price_nonneg (μ : Channel.State) (X : ℝ) (U J P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (x : Site) :
    0 ≤ price β μ X U J P D A x := mul_nonneg (by norm_num)
  (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem single (t : Grid β ν R N) (W : Finset Site) (ω : t.Ω W) (b : ↥(t.B W))
    {i : ℕ} (hi : i < t.f) (hμ : ResamplesWindow β U μ) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ d ∈ D, d.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hv : V ⊆ U)
    (hs : (t.tag W ω b i).2.1 ⊆ V) (hn : t.tag W ω b i ∉ A)
    (hm : ∀ j : Tag, j.2.1 ⊆ V → ∀ k, error μ j k ≤ error ν j k) :
    UniqueCFT.Entropy.cmi (H μ X) (old (truth P)) (old (White.labels J D))
        (fresh (insert (t.tag W ω b i) A)) ≤
      UniqueCFT.Entropy.cmi (H μ X) (old (truth P)) (old (White.labels J D)) (fresh A) +
        allowance t.C (order t.σ) / N^4 + (t.tag W ω b i).2.2^2 *
          ∑ x ∈ V, price β μ X U J P D A x * Scale.windowMass (Geometry.location t.r ω b) (t.length i) x := by
  rw [show insert (t.tag W ω b i) A = A ∪ {t.tag W ω b i} by simp, fresh_union,
    UniqueCFT.Entropy.cmi_chain,add_assoc]
  apply add_le_add_right
  refine (cmi hμ X hp hj hd ha (hs.trans hv) hn (order t.σ)).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (hm _ hs _) (by norm_num)).trans (trial t W ω b hi)
  exact (weighted_sum (fun x => ∑ i : Fin 2, ∫ p,
    ((∫ σ, Channel.signal x σ i ∂(Trial.Magnetic.state β μ X U (J ∪ P) D A p).toMeasure) -
      ∫ σ, Channel.signal x σ i ∂(Trial.Magnetic.state β μ X U J D A p).toMeasure)^2 ∂Magnetic.law μ X A)
    (t.tag W ω b i).2.2 (o := Geometry.location t.r ω b) (l := t.length i) hs).le

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse
end
