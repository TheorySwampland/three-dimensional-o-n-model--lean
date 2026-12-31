module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build

/-! Refinement only changes magnetic legs. Thus the grade survives through the complete marginal density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Flow.Frame (Place)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables} {t : Gain F o} {r : ℕ}

theorem band_yield (A B : ℝ) (a : Spacing) (q : Sphere) (x : Item) :
    band B (Flow.yield A a q x) = band B x := by
  rw [Flow.yield]
  split
  · cases x with
    | inl y =>
      have he (p : QFTInfra.Foundation.Point 2 × Spacing × Fin 2) :
          band B (.inl p) = ∅ := by
        change (Finset.Ico (level B p.2.1.val) (level B p.2.1.val)).image (Prod.mk p.1) = ∅
        rw [Finset.Ico_self,Finset.image_empty]
      exact (he _).trans (he _).symm
    | inr y => rfl
  rfl

theorem atPlace_yield (F : Frame κ) (m : ℕ) (p : Place r) :
    atPlace F (F.yielded m p) = atPlace F p := by
  have he : bins F.ratio.val (F.yielded m p).1 = bins F.ratio.val p.1 := by
    simp only [bins,Frame.yielded,each,band_yield]
    rfl
  exact congrArg Finset.card he

theorem Lift.refined {X : F.Quantity o (Place r)} (hx : t.Lift X (atPlace F))
    (m : ℕ) (θ : ℝ) (S : F.Quantity o ℕ) (hS : S.weight = Weight.one) :
    t.Lift (F.refined m θ X S hS) (atPlace F) := by
  have hh := hx.pull_all (F.yielded m) (F.measurable_yielded m)
  simp only [atPlace_yield] at hh
  unfold Frame.refined
  refine Lift.sum _ fun k => ?_
  cases k with
  | true => exact hx.scale _ _
  | false => exact (hh.weigh _ _).scale _ _

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {V : Family → ℝ}

theorem density (t : Gain F o) (s : F.Solvable ι N r o V) :
    t.Lift s.density (atPlace F) := by
  unfold Frame.Solvable.density
  exact ((t.insert _ _).opened _ _ _).refined _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
