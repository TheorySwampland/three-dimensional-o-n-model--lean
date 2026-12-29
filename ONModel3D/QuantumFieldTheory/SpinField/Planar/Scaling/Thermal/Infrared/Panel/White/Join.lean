module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Noise

/-! Disjoint restrictions of one Gaussian table give independent noisy reports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

open Gaussian (Table)

private theorem split (e : I → H) (f : J → H) (h : Function.Injective (Sum.elim e f)) :
    MeasurePreserving (fun t : Table H => (t ∘ e, t ∘ f))
      (Gaussian.law H) ((Gaussian.law I).prod (Gaussian.law J)) := by
  have hp := White.Predict.sample_independent Gaussian.normal
    (⟨Sum.elim e f, h⟩ : I ⊕ J ↪ H)
  simp only [Measure.infinitePi_eq_pi] at hp
  have hs : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ))
      (Gaussian.law (I ⊕ J)) ((Gaussian.law I).prod (Gaussian.law J)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => Gaussian.normal)
  exact hs.comp hp

variable {A B Y : Ramp.Panel}

private def includeCoord (ha : A.support ⊆ Y.support) : Coord A → Coord Y :=
  fun i => (⟨i.1.val, ha i.1.property⟩, i.2)

private theorem include_injective (ha : A.support ⊆ Y.support) :
    Function.Injective (includeCoord ha) := by
  intro i j h
  exact Prod.ext (Subtype.ext (congrArg (fun x : Coord Y => x.1.val) h))
    (congrArg (fun x : Coord Y => x.2) h)

private theorem disjoint_pair (hd : Disjoint A.support B.support)
    (ha : A.support ⊆ Y.support) (hb : B.support ⊆ Y.support) :
    Function.Injective (Sum.elim (includeCoord ha) (includeCoord hb)) := by
  have hn (i : Coord A) (j : Coord B) (h : includeCoord ha i = includeCoord hb j) : False := by
    have he : i.1.val = j.1.val := congrArg (fun x : Coord Y => x.1.val) h
    exact Finset.disjoint_left.mp hd i.1.property (he.symm ▸ j.1.property)
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (include_injective ha h)
  · exact (hn i j h).elim
  · exact (hn j i h.symm).elim
  · exact congrArg Sum.inr (include_injective hb h)

private theorem restrict_add (X : ℝ) (ha : A.support ⊆ Y.support)
    (hw : ∀ i ∈ A.support, A.weight i = Y.weight i) (σ : SpinConfiguration 2)
    (t : Table (Coord Y)) :
    (t + vector X Y σ) ∘ includeCoord ha = t ∘ includeCoord ha + vector X A σ := by
  funext i
  change t (includeCoord ha i) + Real.sqrt (Y.weight i.1.val / X) * (σ i.1.val).val i.2 =
    t (includeCoord ha i) + Real.sqrt (A.weight i.1.val / X) * (σ i.1.val).val i.2
  rw [hw _ i.1.property]

theorem joint (X : ℝ) (hd : Disjoint A.support B.support)
    (ha : A.support ⊆ Y.support) (hb : B.support ⊆ Y.support)
    (hw : ∀ i ∈ A.support, A.weight i = Y.weight i)
    (hv : ∀ i ∈ B.support, B.weight i = Y.weight i) :
    ∃ (f : Table (Coord Y) → Table (Coord A)) (g : Table (Coord Y) → Table (Coord B)),
      Measurable f ∧ Measurable g ∧
      ∀ (q : Table (Coord A) → ℝ) (r : Table (Coord B) → ℝ), Test q 1 → Test r 1 →
        ∀ σ, Screen.output X Y (fun t => q (f t) * r (g t)) σ =
          Screen.output X A q σ * Screen.output X B r σ := by
  have hp := split _ _ (disjoint_pair hd ha hb)
  refine ⟨fun t => t ∘ includeCoord ha, fun t => t ∘ includeCoord hb,
    hp.measurable.fst, hp.measurable.snd, ?_⟩
  intro q r hq hr σ
  let F (z : Table (Coord A)) := q (z + vector X A σ)
  let G (z : Table (Coord B)) := r (z + vector X B σ)
  have hm : Measurable (fun p : Table (Coord A) × Table (Coord B) => F p.1 * G p.2) :=
    (hq.1.comp (measurable_fst.add measurable_const)).mul
      (hr.1.comp (measurable_snd.add measurable_const))
  have he := integral_map hp.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq, integral_prod_mul F G] at he
  unfold Screen.output Gaussian.smooth
  simp_rw [restrict_add X ha hw, restrict_add X hb hv]
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
