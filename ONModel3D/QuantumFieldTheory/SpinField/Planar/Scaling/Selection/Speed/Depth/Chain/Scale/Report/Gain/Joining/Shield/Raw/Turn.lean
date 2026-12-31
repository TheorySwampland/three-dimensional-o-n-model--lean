module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Exchange

/-! Simultaneously exchange a chosen region of spins and any
involutive permutation of the two private tables. Independent
counting measures are invariant even if the atom types vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

namespace Exchange

theorem count_preserving {k : W × W → W × W} (h : Function.Involutive k) :
    MeasurePreserving k (Measure.count.prod Measure.count) (Measure.count.prod Measure.count) := by
  have hm : Measurable k := measurable_of_finite _
  have he (u : W × W) : Measure.count.prod Measure.count {u} = 1 := by
    obtain ⟨i,j⟩ := u
    rw [← Set.singleton_prod_singleton,Measure.prod_prod]
    simp
  refine ⟨hm,Measure.ext_of_singleton fun p => ?_⟩
  have hs : k ⁻¹' {p} = {k p} := by
    ext z
    exact ⟨fun hz => (h z).symm.trans (congrArg k hz),
      fun hz => (congrArg k hz).trans (h p)⟩
  rw [Measure.map_apply hm (measurableSet_singleton _),hs,he,he]

def lift (k : W × W → W × W) (p : Draw Λ W × Draw Λ W) : Draw Λ W × Draw Λ W :=
  ((p.1.1,(k (p.1.2,p.2.2)).1),p.2.1,(k (p.1.2,p.2.2)).2)

omit [MeasurableSingletonClass W] in
theorem lift_preserving (k : W × W → W × W)
    (hk : MeasurePreserving k (Measure.count.prod Measure.count) (Measure.count.prod Measure.count)) :
    MeasurePreserving (lift (Λ := Λ) k) ((base Λ W).prod (base Λ W)) ((base Λ W).prod (base Λ W)) := by
  let μ := reference 2 Λ
  let ν : Measure W := Measure.count
  exact (middle μ μ ν ν).comp (((MeasurePreserving.id (μ.prod μ)).prod hk).comp (middle μ ν μ ν))

def region (S : Finset Site) (k : W × W → W × W) (hk : Function.Involutive k) :
    Exchange Λ W where
  turn p := (((pin (Λ \ S) p.1 p.2).1,(k (p.1.2,p.2.2)).1),
              (pin (Λ \ S) p.2 p.1).1,(k (p.1.2,p.2.2)).2)
  back := by
    rintro ⟨⟨x,u⟩,⟨y,v⟩⟩
    simp only [Prod.mk.eta,hk (u,v)]
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun i => ?_) rfl)
    · by_cases hi : i.val ∈ S <;> simp [pin,hi]
    by_cases hi : i.val ∈ S <;> simp [pin,hi]
  preserves := (lift_preserving (k ∘ Prod.swap)
    ((count_preserving hk).comp Measure.measurePreserving_swap)).comp
    (exchange_preserving (Λ \ S))

section

variable {I : Type} {A : I → Type}

def patch (R : Finset I) (x y : ∀ i, A i) (i : I) :=
  if i ∈ R then y i else x i

def couple (R : Finset I) (p : (∀ i, A i) × (∀ i, A i)) :=
  (patch R p.1 p.2,patch R p.2 p.1)

theorem twice (R : Finset I) : Function.Involutive (couple (A := A) R) := by
  intro p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases hi : i ∈ R <;> simp [couple,patch,hi]

end

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
