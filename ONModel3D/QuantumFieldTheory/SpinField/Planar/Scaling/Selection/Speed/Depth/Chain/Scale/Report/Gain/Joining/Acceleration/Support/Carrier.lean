module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase

/-! A diagram supported by several cells. Every protected
leg belongs to a particular enlarged cube. The price always
uses the same upper cutoff in the coordinates of this layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

def Carrier (F : Frame κ) (u r : ℝ) (X : Finset Site) (w : Flow.Family) : Prop :=
  Legal F.protect F.ratio.val w.2 ∧ F.Tuned w ∧ ∀ i, ∃ x ∈ X,
    ‖(w.2 i).center - r • embed x‖ + F.protect * (w.2 i).last F.ratio.val < u

abbrev Fiber (F : Frame κ) (u r : ℝ) (X : Finset Site) :=
  {w : Flow.Family // Carrier F u r X w}

abbrev Space (F : Frame κ) (u r : ℝ) (X : Finset Site) := N (Fiber F u r X)

def unit (F : Frame κ) (u r : ℝ) (X : Finset Site) : Fiber F u r X :=
  ⟨⟨0,Fin.elim0⟩,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def point (η : Wide) (x : Fiber F u r X) : Space F u r X :=
  price F η.val x.val • N.dirac x

theorem point_bound (η : Wide) (x : Fiber F u r X) : ‖point η x‖ ≤ price F η.val x.val := by
  rw [point,norm_smul_of_nonneg (price_pos _ _ _).le]
  exact mul_le_of_le_one_right (price_pos _ _ _).le (N.norm_dirac_le _)

theorem origin {w : Flow.Family} :
    Carrier F u r {0} w ↔ ValidLocal F u w := by
  simp only [Carrier,ValidLocal,Finset.mem_singleton,exists_eq_left,map_zero,
    smul_zero,sub_zero]

theorem Carrier.enlarge {w : Flow.Family} (h : Carrier F u r X w)
    (hu : u ≤ v) (hX : X ⊆ Y) : Carrier F v r Y w := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  obtain ⟨x,hx,hi⟩ := h.2.2 i
  exact ⟨x,hX hx,hi.trans_le hu⟩

theorem measurable_carrier (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    MeasurableSet {w : Flow.Family | Carrier F u r X w} := by
  have hl : MeasurableSet {w : Flow.Family | Legal F.protect F.ratio.val w.2} :=
    MeasurableSpace.measurableSet_iInf.mpr fun _ => measurableSet_legal _ _
  suffices he : MeasurableSet {w : Flow.Family | ∀ i, ∃ x ∈ X,
      ‖(w.2 i).center - r • embed x‖ + F.protect * (w.2 i).last F.ratio.val < u} from
    hl.inter (F.measurableSet_tuned.inter he)
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  let S := fun (i : Fin n) (x : Site) => {a : Fin n → Item |
    ‖(a i).center - r • embed x‖ + F.protect * (a i).last F.ratio.val < u}
  have hs (i) (x) : MeasurableSet (S i x) :=
    measurableSet_lt ((((Item.measurable_center.comp (measurable_pi_apply i)).sub
      measurable_const).norm).add (measurable_const.mul
        ((Item.measurable_last _).comp (measurable_pi_apply i)))) measurable_const
  change MeasurableSet {a : Fin n → Item | ∀ i, ∃ x ∈ X, a ∈ S i x}
  simp only [Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun x =>
    (MeasurableSet.const _).inter (hs i x)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
