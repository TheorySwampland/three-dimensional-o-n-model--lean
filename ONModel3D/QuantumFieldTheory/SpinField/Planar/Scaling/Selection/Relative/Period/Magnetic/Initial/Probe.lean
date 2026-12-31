module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Product

/-! Integrate a single remote magnetic point against a smooth compact
probe. Normality permits the exchange of this integral with any local
graph measure without assuming separability in the table norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Network Network.Flow Finset Critical MeasureTheory
open Slot (Local Mass allowance extent extra readAt)
open QFTInfra.Foundation (Point)

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (i : Fin 2)
    (o : F.Tables) (z : Table.Map F.Tone) {ψ : RealTest}

theorem probe_table (hψ : HasCompactSupport ⇑ψ) :
    ∃ J : Table.Map (Local F u × Point 2), ∀ y ∈ tsupport ⇑ψ, ∀ w,
      J (w,y) = readAt hA hu η (single i y) o z w := by
  classical
  obtain ⟨C,hC,hc⟩ := cost F η i hψ
  let s : Flow.Site F.ratio.val F.cost C (Local F u × Point 2) := {
    width := fun _ => η.width
    family := fun p => join (single i p.2) p.1.val
    factor := fun p => if p.2 ∈ tsupport ⇑ψ then (Slot.price F η.val p.1.val)⁻¹ else 0
    width_measurable := measurable_const
    family_measurable := measurable_join.comp (((measurable_single i).comp measurable_snd).prodMk
      (measurable_subtypeVal.comp measurable_fst))
    factor_measurable := Measurable.ite (measurable_snd (isClosed_tsupport _).measurableSet)
      (((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_fst)).inv)
      measurable_const
    nonneg := hC
    positive := fun _ => η.nonneg
    pays := by
      intro p
      split_ifs with hy
      · exact (Slot.pair_bound hA hu η (single i p.2) p.1).trans (hc p.2 hy)
      rw [abs_zero,zero_mul]
      exact hC }
  refine ⟨s.read F.ratio.property F.cost_pos F.period_pos (F.put o η.width z),?_⟩
  intro y hy w
  rw [Flow.Site.read_apply,readAt,Flow.Site.read_apply]
  dsimp only [s,Slot.readSite]
  rw [ite_eq_left hy]

def Probe (ψ : RealTest) (L : Table.Map (Local F u)) : Prop :=
  ∀ M : Mass F u, N.eval _ M L =
    ∫ y, ψ y * N.eval _ M (readAt hA hu η (single i y) o z)

theorem probe (hψ : HasCompactSupport ⇑ψ) :
    ∃ L, Probe hA hu η i o z ψ L := by
  obtain ⟨J,hJ⟩ := probe_table hA hu η i o z hψ
  have hi : Integrable ⇑ψ := ψ.continuous.integrable_of_hasCompactSupport hψ
  let ν := N.density hi
  refine ⟨N.average ν J,fun M => ?_⟩
  have he : N.reindex Prod.swap measurable_swap (N.product ν M) = N.product M ν :=
    N.product_swap ν M
  rw [← N.eval_product,← he,N.eval_reindex,N.eval_product]
  change (∫ y, ψ y * N.average M (N.pre Prod.swap measurable_swap J) y) = _
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport ⇑ψ
  · have hs : N.slice y (N.pre Prod.swap measurable_swap J) =
        readAt hA hu η (single i y) o z := by
      apply Table.ext
      intro w
      rw [N.slice_apply,N.pre_apply]
      exact hJ y hy w
    exact congrArg (fun Q => ψ y * N.eval _ M Q) hs
  simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
