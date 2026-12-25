module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Pair

/-! Two independent spins at one site from two independent labels and two
independent transverse points, non-gaussianity/reconnect/product.md, section
on finite graphs. The exchange of the copies and the half and double angles
preserve the product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {i j : Fin N} {Y : Type}
  {turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j} {good : Set (Disc i j × Disc i j)}

/-- The two spins with labels `x, y` over the transverse pair `p`. -/
def site (h : i ≠ j) (turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j)
    (x y : Label Y) (p : Disc i j × Disc i j) : Spin N × Spin N :=
  (joinSpin h ((turn x.2.2 y.2.2 (flip (x.1*y.1) p)).1,x.2.1/y.2.1),
    joinSpin h ((turn x.2.2 y.2.2 (flip (x.1*y.1) p)).2,x.2.1*y.2.1))

/-- The product sign, the two angles and the unchanged transverse labels. -/
def split (Y : Type) [Group Y] :
    Label Y × Label Y →* (ℤˣ × (Circle × Circle)) × (Y × Y) where
  toFun p := ((p.1.1*p.2.1,(p.1.2.1/p.2.2.1,p.1.2.1*p.2.2.1)),(p.1.2.2,p.2.2.2))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul,Prod.snd_mul,mul_div_mul_comm,mul_mul_mul_comm,Prod.mk_mul_mk]

variable [Group Y]

theorem split_surjective : Function.Surjective (split Y) := by
  rintro ⟨⟨e,a,b⟩,y,z⟩
  obtain ⟨w,hw⟩ := XY.exists_square_root (b/a)
  refine ⟨((e,a*w,y),(1,w,z)),?_⟩
  change ((e*1,(a*w/w,a*w*w)),(y,z)) = ((e,(a,b)),(y,z))
  rw [mul_one,mul_div_cancel_right,mul_assoc,hw,mul_div_cancel]

variable [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}

theorem continuous_site (h : i ≠ j) (hb : IsBlock ν turn good) :
    Continuous fun q : (Label Y × Label Y) × (Disc i j × Disc i j) => site h turn q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (Label Y × Label Y) × (Disc i j × Disc i j) =>
      turn q.1.1.2.2 q.1.2.2.2 (flip (q.1.1.1*q.1.2.1) q.2) :=
    hb.continuous.comp ((by fun_prop : Continuous fun q : (Label Y × Label Y) ×
      (Disc i j × Disc i j) => (q.1.1.2.2,q.1.2.2.2)).prodMk
        (continuous_flip.comp ((by fun_prop : Continuous fun q : (Label Y × Label Y) ×
          (Disc i j × Disc i j) => q.1.1.1*q.1.2.1).prodMk continuous_snd)))
  exact ((continuous_joinSpin h).comp (h1.fst.prodMk (by fun_prop))).prodMk
    ((continuous_joinSpin h).comp (h1.snd.prodMk (by fun_prop)))

/-- The law of one label. -/
def labelLaw (ν : Measure Y) : Measure (Label Y) := fair.prod (XY.uniform.prod ν)

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (labelLaw ν) := by
  unfold labelLaw
  infer_instance

variable [IsTopologicalGroup Y] [SecondCountableTopology Y] [BorelSpace Y]
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

instance : (labelLaw ν).IsHaarMeasure := by
  unfold labelLaw
  infer_instance

variable [CompactSpace Y]

theorem split_preserving :
    MeasurePreserving (split Y) ((labelLaw ν).prod (labelLaw ν))
      ((fair.prod (XY.uniform.prod XY.uniform)).prod (ν.prod ν)) := by
  have hc : Continuous (split Y) := by
    change Continuous fun p : Label Y × Label Y =>
      ((p.1.1*p.2.1,(p.1.2.1/p.2.2.1,p.1.2.1*p.2.2.1)),(p.1.2.2,p.2.2.2))
    fun_prop
  have : ((fair.prod (XY.uniform.prod XY.uniform)).prod (ν.prod ν)).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  exact MonoidHom.measurePreserving hc split_surjective (by rw [measure_univ,measure_univ])

theorem site_preserving (h : i ≠ j) (hb : IsBlock ν turn good) :
    MeasurePreserving
      (fun q : (Label Y × Label Y) × (Disc i j × Disc i j) => site h turn q.1.1 q.1.2 q.2)
      (((labelLaw ν).prod (labelLaw ν)).prod ((discLaw i j).prod (discLaw i j)))
      ((sphereLaw N).prod (sphereLaw N)) := by
  let D := (discLaw i j).prod (discLaw i j)
  let T := fair.prod (XY.uniform.prod XY.uniform)
  have h1 := (split_preserving (ν := ν)).prod (MeasurePreserving.id D)
  have h2 := measurePreserving_prodAssoc T (ν.prod ν) D
  let g (a : ℤˣ × (Circle × Circle)) (c : (Y × Y) × (Disc i j × Disc i j)) := (c.1,flip a.1 c.2)
  have hg : Continuous (Function.uncurry g) :=
    continuous_snd.fst.prodMk (continuous_flip.comp (continuous_fst.fst.prodMk continuous_snd.snd))
  have h3 : MeasurePreserving (fun q => (q.1,g q.1 q.2))
      (T.prod ((ν.prod ν).prod D)) (T.prod ((ν.prod ν).prod D)) :=
    (MeasurePreserving.id T).skew_product hg.measurable
      (.of_forall fun a => ((MeasurePreserving.id (ν.prod ν)).prod (flip_preserving a.1)).map_eq)
  have h4 := (measurePreserving_snd (μ := fair) (ν := XY.uniform.prod XY.uniform)).prod
    hb.preserving
  have h5 := Measure.measurePreserving_swap (μ := XY.uniform.prod XY.uniform) (ν := D)
  have h6 := shuffle_preserving (μ := discLaw i j) (ν := discLaw i j) (ρ := XY.uniform)
    (τ := XY.uniform)
  have h7 := (joinSpin_preserving h).prod (joinSpin_preserving h)
  have he := h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))))
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
