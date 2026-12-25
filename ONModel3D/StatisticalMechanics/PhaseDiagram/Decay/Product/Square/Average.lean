module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Site

/-! Average over the labels of all sites for fixed transverse points,
non-gaussianity/reconnect/product.md, section on finite graphs. The
transverse pairs may be put in the normal order first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {i j : Fin N} {Y I : Type}
  {turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j} {good : Set (Disc i j × Disc i j)}

/-- The two configurations over the transverse pairs `p`. -/
def pattern (h : i ≠ j) (turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j)
    (x y : I → Label Y) (p : I → Disc i j × Disc i j) : (I → Spin N) × (I → Spin N) :=
  (fun a => (site h turn (x a) (y a) (p a)).1,fun a => (site h turn (x a) (y a) (p a)).2)

variable [Group Y] [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}

theorem continuous_pattern (h : i ≠ j) (hb : IsBlock ν turn good) :
    Continuous fun q : ((I → Label Y) × (I → Label Y)) × (I → Disc i j × Disc i j) =>
      pattern h turn q.1.1 q.1.2 q.2 := by
  have hs (a : I) : Continuous fun q : ((I → Label Y) × (I → Label Y)) ×
      (I → Disc i j × Disc i j) => site h turn (q.1.1 a) (q.1.2 a) (q.2 a) := by
    have hc : Continuous fun q : ((I → Label Y) × (I → Label Y)) × (I → Disc i j × Disc i j) =>
        ((q.1.1 a,q.1.2 a),q.2 a) := by fun_prop
    have hd := (continuous_site h hb).comp hc
    exact hd
  unfold pattern
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun a => continuous_fst.comp (hs a)
  · exact continuous_pi fun a => continuous_snd.comp (hs a)

variable [Fintype I] [IsTopologicalGroup Y] [SecondCountableTopology Y] [BorelSpace Y]
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [CompactSpace Y]

/-- The law of the labels of all sites. -/
abbrev labels (I : Type) [Fintype I] (ν : Measure Y) : Measure (I → Label Y) :=
  Measure.pi fun _ => labelLaw ν

theorem pattern_preserving (h : i ≠ j) (hb : IsBlock ν turn good) :
    MeasurePreserving
      (fun q : ((I → Label Y) × (I → Label Y)) × (I → Disc i j × Disc i j) =>
        pattern h turn q.1.1 q.1.2 q.2)
      (((labels I ν).prod (labels I ν)).prod
        (Measure.pi fun _ => (discLaw i j).prod (discLaw i j)))
      ((spinProduct N I).prod (spinProduct N I)) := by
  let D := (discLaw i j).prod (discLaw i j)
  let L := labelLaw ν
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Label Y) (Label Y) I
    (fun _ => L) (fun _ => L)).symm.prod (MeasurePreserving.id (Measure.pi fun _ : I => D))
  have h2 := (measurePreserving_arrowProdEquivProdArrow (Label Y × Label Y)
    (Disc i j × Disc i j) I (fun _ => L.prod L) (fun _ => D)).symm
  have h3 := measurePreserving_pi (fun _ : I => (L.prod L).prod D)
    (fun _ => (sphereLaw N).prod (sphereLaw N)) (fun _ => site_preserving h hb)
  have h4 := measurePreserving_arrowProdEquivProdArrow (Spin N) (Spin N) I
    (fun _ => sphereLaw N) (fun _ => sphereLaw N)
  have he := h4.comp (h3.comp (h2.comp h1))
  exact he

theorem integral_normal (h : i ≠ j) (hb : IsBlock ν turn good)
    (F : (I → Spin N) × (I → Spin N) → ℝ) (p : I → Disc i j × Disc i j) :
    ∃ q : I → Disc i j × Disc i j, (∀ a, q a ∈ good) ∧
      (∫ x, ∫ y, F (pattern h turn x y p) ∂labels I ν ∂labels I ν) =
        ∫ x, ∫ y, F (pattern h turn x y q) ∂labels I ν ∂labels I ν := by
  choose e t q hq ht using fun a => hb.normal (p a)
  refine ⟨q,hq,?_⟩
  let g : I → Label Y := fun a => (e a,1,t a)
  have hi : (labels I ν).IsMulLeftInvariant := Measure.pi.isMulLeftInvariant _
  rw [← integral_mul_left_eq_self (fun x => ∫ y, F (pattern h turn x y q) ∂labels I ν) g]
  have he (x y : I → Label Y) : pattern h turn x y p = pattern h turn (g*x) y q := by
    have hs (a : I) : site h turn (x a) (y a) (p a) = site h turn ((g*x) a) (y a) (q a) := by
      simp only [site,ht,g,Pi.mul_apply,Prod.fst_mul,Prod.snd_mul,one_mul,mul_assoc]
    simp only [pattern,hs]
  simp only [he]

/-- Positivity for all transverse pairs in normal order gives positivity for
the two independent configurations. -/
theorem integral_pattern_nonneg (h : i ≠ j) (hb : IsBlock ν turn good)
    {F : (I → Spin N) × (I → Spin N) → ℝ} (hF : Continuous F)
    (hp : ∀ q : I → Disc i j × Disc i j, (∀ a, q a ∈ good) →
      0 ≤ ∫ x, ∫ y, F (pattern h turn x y q) ∂labels I ν ∂labels I ν) :
    0 ≤ ∫ s, F s ∂(spinProduct N I).prod (spinProduct N I) := by
  have hm := pattern_preserving (I := I) h hb
  have hc := hF.comp (continuous_pattern (I := I) h hb)
  have b1 : BorelSpace (I → Label Y) := inferInstance
  have b2 : SecondCountableTopology (I → Label Y) := inferInstance
  have b3 : BorelSpace (I → Disc i j × Disc i j) := inferInstance
  have b4 : SecondCountableTopology (I → Disc i j × Disc i j) := inferInstance
  have b5 : BorelSpace ((I → Label Y) × (I → Label Y)) := Prod.borelSpace
  have b6 : BorelSpace (((I → Label Y) × (I → Label Y)) × (I → Disc i j × Disc i j)) :=
    Prod.borelSpace
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable]
  refine (integral_nonneg fun p => ?_).trans_eq (integral_prod_symm _
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have hs : (∫ z, F (pattern h turn z.1 z.2 p) ∂(labels I ν).prod (labels I ν)) =
      ∫ x, ∫ y, F (pattern h turn x y p) ∂labels I ν ∂labels I ν :=
    integral_prod _ ((hc.comp (by fun_prop : Continuous fun z : (I → Label Y) × (I → Label Y) =>
      (z,p))).integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨q,hq,he⟩ := integral_normal h hb F p
  exact (hp q hq).trans_eq (he.symm.trans hs.symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
