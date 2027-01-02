module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Quiet

/-! A prescribed word on the empty set is the unit input in degree zero and vanishes in positive degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r ∅ η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥(∅ : Finset Site) → A)


open Acceleration.Support (Layout point unit)
open Activation.Route.Trace (Quiet reverse_zero)
set_option maxHeartbeats 1000000

theorem empty_product {v s : ℝ} {P : Fin 0 → Finset Site}
    (L : Acceleration.Support.Layout F u v r s P X) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (x : ∀ i, Space F u r (P i)) :
    L.product θ hA hu x = point θ (unit F v s X) := by
  have he : x = fun i => point θ (unit F u r (P i)) := funext fun i => Fin.elim0 i
  rw [he,Acceleration.Support.Layout.product_point,Seed.assemble_unit]

omit [Fintype A] in
theorem empty_assigned (e : Fin 0 → V) :
    Seed.assigned S J W (X := ∅) (Y := ∅) Subset.rfl rfl c e = point θ (unit F u r ∅) := by
  let y := Seed.splitEquiv A (X := ∅) (Y := ∅) Subset.rfl c
  have hb : Seed.background S W (Seed.rest (∅ \ ∅)) y.2 =
      point θ (unit F (r/2) r (∅ \ ∅)) := by
    unfold Seed.background
    exact empty_product _ S.protect S.small _
  change Seed.Append.extend θ S.pos S.lower (Subset.rfl : (∅ : Finset Site) ⊆ ∅)
    (Seed.background S W (Seed.rest (∅ \ ∅)) y.2)
    (((Seed.choice S J y.1).chosen ∅ 0 rfl) e) = _
  rw [hb,Seed.Append.extend_unit]
  have hi : (Seed.choice S J y.1).chosen ∅ 0 rfl e = point θ (unit F (r/2) r ∅) := by
    unfold Acceleration.Start.Source.chosen Acceleration.Start.Source.product
    exact empty_product _ S.protect S.small _
  rw [hi,Acceleration.Start.includeCell_point]
  rfl

omit [Fintype A] in
theorem empty_polynomial (e : Fin 0 → V) :
    Seed.polynomial S J W c 0 e =
      Seed.stamp F u r ∅ ∅ (point θ (unit F u r ∅)) := by
  let z : ↥((∅ : Finset Site).powersetCard 0) :=
    ⟨∅,mem_powersetCard.mpr ⟨Subset.rfl,rfl⟩⟩
  rw [Seed.polynomial,_root_.sum_apply,sum_eq_single_of_mem z (mem_univ z)]
  · exact congrArg (Seed.stamp F u r ∅ ∅) (empty_assigned S J W c e)
  intro w _ hn
  exact (hn (Subtype.ext (Subset.antisymm (mem_powersetCard.mp w.property).1 (empty_subset _)))).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
