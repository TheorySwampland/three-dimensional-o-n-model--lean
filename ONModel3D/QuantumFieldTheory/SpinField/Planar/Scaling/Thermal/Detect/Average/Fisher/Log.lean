module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Update
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Integrable

/-! Log likelihood of a fresh Gaussian panel after a mixed thermal report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Budget.Trial
open Stress.Fixed.Construction.Posterior

private theorem updated_weight (ν : Channel.State) (X : ℝ) (U : Finset Site) (Y : Panel)
    {D : Finset White.Tag} (A : Finset Magnetic.Tag)
    (hd : Disjoint D Y.read.toRight) {p q : Magnetic.Sample} (hs : p.1.1 = q.1.1)
    (hw : ∀ j ∈ D, p.1.2 j = q.1.2 j) (hb : p.2 = q.2) :
    Trial.Magnetic.weight β ν X U (D ∪ Y.read.toRight) A q =
      Real.exp ((∑ i, White.panel Y q.1.2 i ^ 2) / 2) *
        (Trial.Magnetic.weight β ν X U D A p * likelihood (input X Y) (White.panel Y q.1.2) p.1.1) := by
  have he : ∑ j ∈ D, White.entry X j q.1 = ∑ j ∈ D, White.entry X j p.1 :=
    sum_congr rfl fun j hj => White.entry_on (congrFun hs.symm _) (hw j hj).symm
  have ha : Magnetic.factor A q = Magnetic.factor A p := by
    simp only [Magnetic.factor, Magnetic.channel, hs, hb]
  rw [Trial.Magnetic.weight, White.weight, sum_union hd, Real.exp_add, he, panel_score, ha,
    Trial.Magnetic.weight, White.weight, hs]
  ring

theorem updated_mean (ν : Channel.State) (X : ℝ) (U J : Finset Site) (Y : Panel)
    {D : Finset White.Tag} (A : Finset Magnetic.Tag)
    (hd : Disjoint D Y.read.toRight) (p q : Magnetic.Sample)
    (hs : ∀ η, fillRegion (U \ J) p.1.1 η = fillRegion (U \ J) q.1.1 η)
    (hw : ∀ j ∈ D, p.1.2 j = q.1.2 j) (hb : p.2 = q.2)
    {f : Channel.Field → ℝ} (hf : Measurable f) :
    (∫ σ, f σ ∂(Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A q).toMeasure) =
      ∫ σ, f σ ∂Precision.post (Trial.Magnetic.state β ν X U J D A p) (input X Y)
        (White.panel Y q.1.2) := by
  let y := White.panel Y q.1.2
  let C := Real.exp ((∑ i, y i ^ 2) / 2)
  have hm (i) := (continuous_input X Y i).measurable
  have hl := measurable_likelihood hm y
  have hfl : Measurable (fun σ => f σ * likelihood (input X Y) y σ) := hf.mul hl
  have hc : C ≠ 0 := (Real.exp_pos _).ne'
  have he (η : Pattern 2 (U \ J)) :
      Trial.Magnetic.weight β ν X U (D ∪ Y.read.toRight) A (Magnetic.fill (U \ J) (q,η)) =
        C * (Trial.Magnetic.weight β ν X U D A (Magnetic.fill (U \ J) (p,η)) *
          likelihood (input X Y) y (fillRegion (U \ J) p.1.1 η)) :=
    updated_weight ν X U Y A hd (p := Magnetic.fill (U \ J) (p,η))
      (q := Magnetic.fill (U \ J) (q,η)) (hs η) hw hb
  rw [Precision.integral_post _ hm, Stress.Fixed.Construction.Posterior.posterior, Trial.Magnetic.state_average _ _ _ _ _ _ _ hf,
    Trial.Magnetic.state_average _ _ _ _ _ _ _ hfl, Trial.Magnetic.state_average _ _ _ _ _ _ _ hl,
    div_div_div_cancel_right₀ (Trial.Magnetic.density_pos ..).ne']
  unfold Trial.Magnetic.density
  simp only [he, ← hs, mul_assoc, integral_const_mul, mul_div_mul_left _ _ hc]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun η => by ring)

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Budget.Trial
open Stress.Fixed.Construction.Posterior
open Shell.Fisher (replaceState)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (Y : Panel)

variable (β) in
def logPanel (p : Magnetic.Sample) :=
  Real.log (Trial.Magnetic.density β ν X U J (D ∪ Y.read.toRight) A p /
    Trial.Magnetic.density β ν X U J D A p) +
  (Real.log (Precision.normalizer (↥Y.support × Fin 2)) -
    (∑ i, White.panel Y p.1.2 i ^ 2) / 2)

theorem measurable_logPanel : Measurable (logPanel β ν X U J D A Y) := by
  have hw : Measurable (fun p : Magnetic.Sample => White.panel Y p.1.2) :=
    (White.measurable_panel Y).comp measurable_fst.snd
  exact ((Trial.Magnetic.measurable_density ..).div (Trial.Magnetic.measurable_density ..)).log.add
    (measurable_const.sub ((Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hw).pow_const _).div_const _))

variable {U D A}

theorem logPanel_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) :
    Magnetic.On J (D ∪ Y.read.toRight) A (logPanel β ν X U J D A Y) := by
  intro p q hs hw hb
  have ht : White.panel Y p.1.2 = White.panel Y q.1.2 :=
    funext fun i => congrFun
      (hw _ (mem_union_right _ (read_mem Y i.1))) i.2
  have hd' (j) (hj : j ∈ D ∪ Y.read.toRight) : j.1 ∈ U :=
    (mem_union.mp hj).elim (hd j) fun h => hy (site_mem h)
  rw [logPanel, logPanel, ht, Trial.Magnetic.density_on ν X J hd' ha p q hs hw hb,
    Trial.Magnetic.density_on ν X J hd ha p q hs (fun i h => hw i (mem_union_left _ h)) hb]

variable {J}

theorem fresh_log (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (he : Disjoint D Y.read.toRight) (p : Magnetic.Sample) (σ : Channel.Field)
    (hs : ∀ η, fillRegion (U \ J) p.1.1 η = fillRegion (U \ J) σ η)
    (hj : ∀ i ∈ J, p.1.1 i = σ i) (w : Noise) :
    logPanel β ν X U J D A Y (append X Y.read.toRight (Shell.Fisher.replaceState (p,σ),w)) =
      Precision.logOutput (Trial.Magnetic.state β ν X U J D A p) (input X Y) (σ, White.panel Y w) := by
  let q := append X Y.read.toRight (Shell.Fisher.replaceState (p,σ),w)
  let y := White.panel Y q.1.2
  let C := Real.exp ((∑ i, y i ^ 2) / 2)
  have hm (i) := (continuous_input X Y i).measurable
  have hl := measurable_likelihood hm y
  have hw (j) (h : j ∈ D) : p.1.2 j = q.1.2 j := by
    simp only [q, append, refresh, renew, ite_eq_right (disjoint_left.mp he h)]
    rfl
  have ht (η : Pattern 2 (U \ J)) :
      Trial.Magnetic.weight β ν X U (D ∪ Y.read.toRight) A (Magnetic.fill (U \ J) (q,η)) =
        C * (Trial.Magnetic.weight β ν X U D A (Magnetic.fill (U \ J) (p,η)) *
          likelihood (input X Y) y (fillRegion (U \ J) p.1.1 η)) :=
    updated_weight ν X U Y A he (p := Magnetic.fill (U \ J) (p,η))
      (q := Magnetic.fill (U \ J) (q,η)) (hs η) hw rfl
  have hdens : Trial.Magnetic.density β ν X U J (D ∪ Y.read.toRight) A q /
      Trial.Magnetic.density β ν X U J D A q = C *
        (∫ ω, likelihood (input X Y) y ω ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure) := by
    rw [← Trial.Magnetic.density_on ν X J hd ha p q hj hw (fun _ _ => rfl),
      Trial.Magnetic.state_average ν X U J D A p hl]
    unfold Trial.Magnetic.density
    simp only [ht, integral_const_mul, mul_div_assoc]
  have hrep : Precision.report (input X Y) (σ, White.panel Y w) = y :=
    (panel_report X Y (Shell.Fisher.replaceState (p,σ)) w).symm
  have hc : 0 < C := Real.exp_pos _
  rw [logPanel, hdens, Real.log_mul hc.ne' (evidence_pos _ hm y).ne',
    Precision.logOutput_eq _ hm, Precision.likelihood_relative, hrep]
  dsimp only [C, y]
  rw [Real.log_exp]
  ring

theorem logPanel_integrable (J : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (he : Disjoint D Y.read.toRight) :
    Integrable (logPanel β ν X U J D A Y) (Magnetic.law ν X A) := by
  let K := ↥Y.support × Fin 2
  have hs := continuous_input X Y
  obtain ⟨B,hB⟩ := Precision.signal_bound hs
  have hi : Integrable (fun z : K → ℝ => ∑ i, z i ^ 2) (Heat.noise K) :=
    integrable_finsetSum _ fun i _ => Heat.integrable_noise_sq i
  have hw := ((panel_preserving Y).integrable_comp_of_integrable hi).comp_snd (Magnetic.law ν X A)
  have ht := (integrable_const |Real.log (Precision.normalizer K)|).add
    (hw.add (integrable_const (Fintype.card K * (2 * B)^2)))
  have hm := measurable_logPanel (β := β) ν X U J D A Y
  have hp := append_preserving ν X A Y.read.toRight
  apply (hp.integrable_comp hm.aestronglyMeasurable).mp
  refine ht.mono' (hm.comp hp.measurable).aestronglyMeasurable (ae_of_all _ ?_)
  rintro ⟨p,w⟩
  have hf := fresh_log (β := β) ν X Y (J := J) hd ha he p p.1.1 (fun _ => rfl) (fun _ _ => rfl) w
  change ‖logPanel β ν X U J D A Y (append X Y.read.toRight (Shell.Fisher.replaceState (p,p.1.1),w))‖ ≤ _
  rw [hf, Real.norm_eq_abs]
  exact Precision.log_bound _ hs hB (p.1.1, White.panel Y w)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher
end
