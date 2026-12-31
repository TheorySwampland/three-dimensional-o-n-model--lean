module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Input

/-! Exchange the two independent reference samples on the unpinned
coordinates and their private tables. This involution preserves
the product reference before the likelihood is inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open MeasureTheory StatisticalMechanics
open scoped Classical

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {Λ P Q : Finset Site}

/-- The middle transposition of four product factors. -/
theorem middle {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure W) (σ : Measure Y) (τ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite σ] [SFinite τ] :
    MeasurePreserving (fun x : (X × W) × Y × Z => ((x.1.1,x.2.1),x.1.2,x.2.2))
      ((μ.prod ν).prod (σ.prod τ)) ((μ.prod σ).prod (ν.prod τ)) := by
  have hs : MeasurePreserving Prod.swap (ν.prod σ) (σ.prod ν) := Measure.measurePreserving_swap
  have hi := MeasurePreserving.id μ
  have ht := (measurePreserving_prodAssoc σ ν τ).comp
    ((hs.prod (MeasurePreserving.id τ)).comp ((measurePreserving_prodAssoc ν σ τ).symm _))
  exact ((measurePreserving_prodAssoc μ σ (ν.prod τ)).symm _).comp
    ((hi.prod ht).comp (measurePreserving_prodAssoc μ ν (σ.prod τ)))

def pin (P : Finset Site) (x y : Pattern 2 Λ × W) : Pattern 2 Λ × W :=
  (fun i => if i.val ∈ P then x.1 i else y.1 i,y.2)

theorem measurable_pin (P : Finset Site) :
    Measurable (fun z : (Pattern 2 Λ × W) × Pattern 2 Λ × W => pin P z.1 z.2) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_snd.snd
  by_cases hi : i.val ∈ P
  · simpa only [pin,ite_eq_left hi] using! (measurable_pi_apply i).comp measurable_fst.fst
  simpa only [pin,ite_eq_right hi] using! (measurable_pi_apply i).comp measurable_snd.fst

omit [MeasurableSpace W] in
theorem pin_twice (h : P ⊆ Q) (x y z : Pattern 2 Λ × W) :
    pin Q (pin P x y) z = pin P x (pin Q y z) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i.val ∈ P
  · simp [pin,hi,h hi]
  simp [pin,hi]

omit [MeasurableSpace W] in
theorem pin_back (P : Finset Site) (x y : Pattern 2 Λ × W) :
    pin P (pin P x y) (pin P y x) = x := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i.val ∈ P <;> simp [pin,hi]

def exchange (P : Finset Site) (u : (Pattern 2 Λ × W) × Pattern 2 Λ × W) :=
  (pin P u.1 u.2,pin P u.2 u.1)

private theorem exchange_spin (P : Finset Site) :
    MeasurePreserving
      (fun u : Pattern 2 Λ × Pattern 2 Λ =>
        ((fun i : ↥Λ => if i.val ∈ P then u.1 i else u.2 i),
          fun i : ↥Λ => if i.val ∈ P then u.2 i else u.1 i))
      ((reference 2 Λ).prod (reference 2 Λ)) ((reference 2 Λ).prod (reference 2 Λ)) := by
  let f (i : ↥Λ) (u : Spin 2 × Spin 2) :=
    (if i.val ∈ P then u.1 else u.2,if i.val ∈ P then u.2 else u.1)
  let μ := sphereLaw 2
  have hf (i) : MeasurePreserving (f i) (μ.prod μ) (μ.prod μ) := by
    by_cases hi : i.val ∈ P
    · simp only [f,ite_eq_left hi]
      exact MeasurePreserving.id _
    simp only [f,ite_eq_right hi]
    exact Measure.measurePreserving_swap
  have ht := measurePreserving_arrowProdEquivProdArrow (Spin 2) (Spin 2) (↥Λ)
    (fun _ => μ) (fun _ => μ)
  exact ht.comp ((measurePreserving_pi _ _ hf).comp (ht.symm _))

theorem exchange_preserving [Fintype W] [MeasurableSingletonClass W] (P : Finset Site) :
    MeasurePreserving (exchange (Λ := Λ) (W := W) P)
      ((base Λ W).prod (base Λ W)) ((base Λ W).prod (base Λ W)) := by
  let μ := reference 2 Λ
  let ν : Measure W := Measure.count
  have hs : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  exact (middle μ μ ν ν).comp (((exchange_spin P).prod hs).comp (middle μ ν μ ν))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
