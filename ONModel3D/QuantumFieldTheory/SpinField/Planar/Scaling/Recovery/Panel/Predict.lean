module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! A conditional prediction on a finite spin record and its pullback
to the full lattice. Small information loss controls the error after
the added Gaussian noise is integrated out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Panel

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open LayerBridge.Exterior (read continuous_read)
open Report.White.Predict (Coord vector)
open Recovery.Layer (pair pair_fst pair_snd panelCost pair_info)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V]

theorem posterior (P : Measure (U × V)) [IsProbabilityMeasure P]
    {F : V → ℝ} (hf : Test F 1) :
    ∃ Z : U → ℝ, Test Z 1 ∧ Report.White.Predict.Represents P P.fst F Z := by
  refine ⟨_,hf.averaged (condDistrib Prod.snd Prod.fst P),fun H hH => ?_⟩
  simpa only [mul_comm, Measure.fst] using
    Gap.Report.disintegrate (μ := P) measurable_snd measurable_fst hf hH

variable {ν : ProbabilityMeasure Ω} {A B : Finset Site} {Y : Ramp.Panel}
    {X d : ℝ} {F : Ω → ℝ}

theorem pull (τ : Ω) (hf : Test F 1) (hs : DependsOn F (B : Set Site))
    {Z : Pattern 2 A → ℝ} (hz : Test Z 1)
    (he : Report.White.Predict.Represents (pair ν A B) (pair ν A B).fst
      (F ∘ fillRegion B τ) Z) :
    Prediction.Represents ν (A : Set Site) F (Z ∘ read A) := by
  intro H hH h
  let K := H ∘ fillRegion A τ
  have hk : Test K 2 :=
    ⟨hH.1.comp (continuous_fill A τ).measurable,fun _ => (hH.2 _).trans one_le_two⟩
  have hh := he K hk
  have hm := (continuous_read (N := 2) A).measurable.prodMk (continuous_read B).measurable
  have hp := hk.paired (hf.comp (continuous_fill B τ).measurable)
  rw [pair_fst,pair,integral_map hm.aemeasurable hp.1.aestronglyMeasurable,
    integral_map (continuous_read A).measurable.aemeasurable
      (hk.mul hz).1.aestronglyMeasurable] at hh
  simpa only [K,Function.comp_apply,fill hs,fill h,mul_comm] using hh

private theorem first {M : Measure U} [IsProbabilityMeasure M]
    {S T : U → ℝ} (hs : Test S 1) (ht : Test T 1)
    (hd : 0 < d) (h : (∫ x, |S x - T x|^2 ∂M) ≤ d^2) :
    (∫ x, |S x - T x| ∂M) ≤ d := by
  have hi : MemLp (fun x => |S x - T x|) 2 M :=
    MemLp.of_bound (hs.1.sub ht.1).norm.aestronglyMeasurable 2 (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans
        ((add_le_add (hs.2 x) (ht.2 x)).trans_eq one_add_one_eq_two))
  exact le_of_sq_le_sq ((Stiffness.Stem.sq_integral_le hi).trans h) hd.le

/-- The noisy panel approximates the true spin prediction, for every
bounded upper-side mark, on the original infinite-volume probability space. -/
theorem predict (hν : IsFreeBoundaryState betaChi ν)
    (hs : Y.support ⊆ A) (hab : Disjoint A B)
    (hd : 0 < d)
    (hc : Report.Layer.cmi ν ∅ B A ≤ (panelCost ν X Y B).toReal + d^4/8)
    (hf : Test F 1) (hb : DependsOn F (B : Set Site)) :
    ∃ (Z : Ω → ℝ) (q : Report.Gaussian.Table (Coord Y) → ℝ),
      Test Z 1 ∧ Prediction.Represents ν (A : Set Site) F Z ∧ Test q 1 ∧
      (∫ σ, |Z σ - Report.Gaussian.smooth q (vector X Y σ)| ∂ν.toMeasure) ≤ d := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let : Nonempty (Pattern 2 A) := ⟨read A τ⟩
  let : Nonempty (Pattern 2 B) := ⟨read B τ⟩
  let := pair_probability ν A B
  let γ := Report.Gaussian.law (Coord Y)
  have hf' := hf.comp (continuous_fill B τ).measurable
  obtain ⟨Z,hz,he⟩ := posterior (pair ν A B) hf'
  obtain ⟨hk,hk'⟩ := pair_info hν hab
  have hy := measurable_experiment τ A X Y
  rw [← hk',← cost_eq ν τ X B hs] at hc
  obtain ⟨q,hq,hq'⟩ := Report.White.Predict.recover γ hy rfl hf' hz he hk hc
  have ht := Report.White.Predict.mean_test γ hy hq
  have hl := first hz ht hd hq'
  have ht' : Measurable (fun x => |Z x - Report.White.Predict.mean γ (experiment τ A X Y) q x|) :=
    (hz.1.sub ht.1).norm
  rw [pair_fst,integral_map (continuous_read A).measurable.aemeasurable
    ht'.aestronglyMeasurable] at hl
  refine ⟨Z ∘ read A,q,hz.comp (continuous_read A).measurable,pull τ hf hb hz he,hq,?_⟩
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))) hl
  have hh : Report.White.Predict.mean γ (experiment τ A X Y) q (read A σ) =
      Report.Gaussian.smooth q (vector X Y σ) := by
    unfold Report.White.Predict.mean
    simp_rw [experiment_eq τ X hs]
    rfl
  exact congrArg (fun x => |Z (read A σ) - x|) hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Panel
end
