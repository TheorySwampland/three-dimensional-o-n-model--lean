module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Disjoint noise coordinates give the cross term for the quadratic score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Screen (output)
open Finset

def Part (A Y : Ramp.Panel) : Prop :=
  A.support ⊆ Y.support ∧ ∀ i ∈ A.support, A.weight i = Y.weight i

variable {A B Y : Ramp.Panel} {ν : ProbabilityMeasure Ω} {X t : ℝ} {f : Ω → ℝ}

def Maps (X : ℝ) (A Y : Ramp.Panel)
    (p : Gaussian.Table (Coord Y) → Gaussian.Table (Coord A)) : Prop :=
  Measurable p ∧ ∀ q : Query A, Test q 1 →
    ∀ σ, output X Y (q ∘ p) σ = output X A q σ

theorem factors (X : ℝ) (hd : Disjoint A.support B.support) (ha : Part A Y) (hb : Part B Y) :
    ∃ (p : Gaussian.Table (Coord Y) → Gaussian.Table (Coord A))
      (s : Gaussian.Table (Coord Y) → Gaussian.Table (Coord B)),
        Maps X A Y p ∧ Maps X B Y s ∧
        ∀ (q : Query A) (r : Query B), Test q 1 → Test r 1 → ∀ σ,
          output X Y (fun z => q (p z) * r (s z)) σ =
            output X A q σ * output X B r σ := by
  obtain ⟨p,s,hp,hs,h⟩ := joint X hd ha.1 hb.1 ha.2 hb.2
  have ho {E : Type} [MeasurableSpace E] : Test (fun _ : E => (1 : ℝ)) 1 :=
    ⟨measurable_const, fun _ => (abs_of_pos one_pos).le⟩
  refine ⟨p,s,⟨hp,fun q hq σ => ?_⟩,⟨hs,fun r hr σ => ?_⟩,h⟩
  · simpa only [output, Gaussian.smooth, Function.comp_apply, integral_const,
      probReal_univ,one_smul,mul_one] using h q _ hq ho σ
  · simpa only [output, Gaussian.smooth, Function.comp_apply, integral_const,
      probReal_univ,one_smul,one_mul] using h _ r ho hr σ

theorem Part.lift (ha : Part A Y) (X : ℝ) {q : Query A} (hq : Test q 1) :
    ∃ q' : Query Y, Test q' 1 ∧ output X Y q' = output X A q := by
  let B : Ramp.Panel := ⟨∅,fun _ => 0⟩
  obtain ⟨p,_,hp,_⟩ := factors (B := B) X (disjoint_empty_right _) ha
    ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim⟩
  exact ⟨q ∘ p,hq.comp hp.1,funext (hp.2 q hq)⟩

theorem grow (hd : Disjoint A.support B.support) (ha : Part A Y) (hb : Part B Y)
    {q : Query A} {r : Query B} (hf : Test f 1) (hq : Test q 1) (hr : Test r 1)
    (ht : 0 ≤ t) (hw : t ≤ ∫ σ, (f σ - output X A q σ) * output X B r σ ∂ν.toMeasure) :
    ∃ q' : Query Y, Test q' 1 ∧
      (∫ σ, score X A f q σ ∂ν.toMeasure) + t^2 ≤ ∫ σ, score X Y f q' σ ∂ν.toMeasure := by
  obtain ⟨p,s,hp,hs,h⟩ := factors X hd ha hb
  have hu := hq.comp hp.1
  have hv := hr.comp hs.1
  refine ⟨adjust t (q ∘ p) (r ∘ s),adjust_test t hu hv,?_⟩
  have hi := score_integrable ν X hf hq
  have hj := (((hf.mul (Screen.test X hr)).integrable ν.toMeasure).sub'
    (((Screen.test X hq).mul (Screen.test X hr)).integrable ν.toMeasure)).const_mul (2*t)
  have hj' : Integrable (fun σ => 2*t*((f σ - output X A q σ) * output X B r σ)) ν.toMeasure := by
    simp only [sub_mul]
    exact hj
  have hz := score_integrable ν X hf (adjust_test t hu hv)
  have he := integral_mono ((hi.add hj').sub' (integrable_const (t^2))) hz (fun σ => by
    have hh := score_adjust X t hf hu hv σ
    have hsq := hp.2 _ (square_test hq) σ
    change output X Y (fun z => (q ∘ p) z * (q ∘ p) z) σ = _ at hsq
    have hc := h q r hq hr σ
    change output X Y (fun z => (q ∘ p) z * (r ∘ s) z) σ = _ at hc
    unfold score at *
    rw [hs.2 r hr σ, hc, hp.2 q hq σ,hsq,← sub_mul] at hh
    exact hh)
  rw [integral_sub (hi.add hj') (integrable_const _)] at he
  simp only [Pi.add_apply] at he
  rw [integral_add hi hj', integral_const, probReal_univ,one_smul, integral_const_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left hw ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
