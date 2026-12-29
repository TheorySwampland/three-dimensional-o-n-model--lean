module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-! Functions of the hidden sample and of all letters, conditioned on the
letters. The result is a vector of the actual letter law. Neither the
second nor any other moment increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter MeasureTheory ProbabilityTheory Reference
open Meet.Reading (Hilbert event measurable_event mark)
open scoped Classical ENNReal RealInnerProductSpace ProbabilityTheory Topology

variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)

/-- The private letters given the hidden sample. -/
def letter : Kernel Ω (Site → A) := ⟨U.given,U.measurable_given⟩

instance : IsMarkovKernel (letter U) := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (U.given x))⟩

/-- The hidden sample together with all its letters. -/
def joint : Measure (Ω × (Site → A)) := μ.toMeasure ⊗ₘ letter U

instance : IsProbabilityMeasure (joint U μ) := by
  unfold joint
  infer_instance

theorem hidden : MeasurePreserving Prod.fst (joint U μ) μ.toMeasure :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

variable {U μ} {q : Letters A}

theorem visible (hq : U.draw μ = q) : MeasurePreserving Prod.snd (joint U μ) q.toMeasure := by
  subst hq
  exact ⟨measurable_snd,Measure.snd_compProd _ _⟩

/-- Conditioning on all letters. -/
def cond (hq : U.draw μ = q) : Lp ℝ 2 (joint U μ) →L[ℝ] Hilbert q :=
  ContinuousLinearMap.adjoint (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (visible hq)).toContinuousLinearMap

theorem cond_inner (hq : U.draw μ = q) (F : Hilbert q) (G : Lp ℝ 2 (joint U μ)) :
    ⟪F,cond hq G⟫ = ∫ p, F p.2*G p ∂(joint U μ) := by
  rw [cond,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving F (visible hq)] with p hp
  change ⟪(Lp.compMeasurePreserving Prod.snd (visible hq) F) p,G p⟫ = _
  rw [hp]
  simp only [RCLike.inner_apply,conj_trivial,Function.comp_apply]
  exact mul_comm _ _

theorem cond_mark (hq : U.draw μ = q) {B : Set (Site → A)} (hB : MeasurableSet B)
    (G : Lp ℝ 2 (joint U μ)) :
    ⟪mark q hB,cond hq G⟫ = ∫ p in Prod.snd ⁻¹' B, G p ∂(joint U μ) := by
  rw [cond_inner,← integral_indicator (measurable_snd hB)]
  have h := (visible hq).quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top q.toMeasure B) (c := (1:ℝ)))
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  have hp' : (mark q hB) p.2 = B.indicator (fun _ => (1:ℝ)) p.2 := hp
  rw [hp']
  by_cases hb : p.2 ∈ B
  · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' B from hb),one_mul]
  · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' B from hb),
      zero_mul]

theorem cond_word (hq : U.draw μ = q) (S : Finset Site) (x : ↥S → A) (G : Lp ℝ 2 (joint U μ)) :
    ⟪(Hilbert.tests q).word S x,cond hq G⟫ =
      ∫ p in Prod.snd ⁻¹' event S x, G p ∂(joint U μ) :=
  cond_mark hq (measurable_event S x) G

/-- The vector is a version of the conditional expectation. -/
theorem cond_ae (hq : U.draw μ = q) (G : Lp ℝ 2 (joint U μ)) :
    ⇑(cond hq G) ∘ Prod.snd =ᵐ[joint U μ]
      (joint U μ)[G | MeasurableSpace.comap Prod.snd inferInstance] := by
  have hi : Integrable G (joint U μ) := (Lp.memLp G).integrable (by norm_num)
  have hF := (Lp.memLp (cond hq G)).comp_measurePreserving (visible hq)
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le hi
    (fun B _ _ => (hF.integrable (by norm_num)).integrableOn) ?_ ?_
  · rintro _ ⟨B,hB,rfl⟩ _
    rw [← cond_mark hq hB G]
    refine (setIntegral_map hB (f := ⇑(cond hq G)) ?_ measurable_snd.aemeasurable).symm.trans ?_
    · rw [(visible hq).map_eq]
      exact (Lp.memLp _).aestronglyMeasurable
    rw [(visible hq).map_eq]
    exact (L2.inner_indicatorConstLp_one hB (measure_ne_top _ _) (cond hq G)).symm
  · exact ((Lp.stronglyMeasurable (cond hq G)).comp_measurable
      (comap_measurable Prod.snd)).aestronglyMeasurable

theorem cond_moment (hq : U.draw μ = q) (G : Lp ℝ 2 (joint U μ)) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (cond hq G) r q.toMeasure ≤ eLpNorm G r (joint U μ) := by
  rw [← eLpNorm_comp_measurePreserving (Lp.memLp _).aestronglyMeasurable (visible hq),
    eLpNorm_congr_ae (cond_ae hq G)]
  exact eLpNorm_condExp_le_eLpNorm _ hr

/-- A vector of a positive letter law is determined by its finite pairings. -/
theorem word_ext (hp : ∀ S x, 0 < entries q S x) {F G : Hilbert q}
    (h : ∀ S x, ⟪(Hilbert.tests q).word S x,F⟫ = ⟪(Hilbert.tests q).word S x,G⟫) : F = G := by
  let P := Hilbert.sample q hp
  have hS (S : Finset Site) : P.localize S F = P.localize S G := by
    rw [P.localize_apply,P.localize_apply]
    refine congrArg ((Hilbert.tests q).expand S) (funext fun x => ?_)
    exact congrArg ((entries q S x)⁻¹ * ·) (h S x)
  exact tendsto_nhds_unique (full_localize hp F)
    ((full_localize hp G).congr fun n => (hS (box n)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
