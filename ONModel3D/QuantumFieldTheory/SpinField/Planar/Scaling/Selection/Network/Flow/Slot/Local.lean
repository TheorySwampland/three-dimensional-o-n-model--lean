module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local families in a protected cube. Their gap integral uses the same upper endpoint for every family in the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open MeasureTheory
open QFTInfra.Foundation (Point radius)
open Current.Multiple (radius_le_norm)

variable {κ : Type} (F : Frame κ)

/-- A legal family, with units from the period lattice, whose protected
balls lie strictly inside the open cube of half-width `u`. -/
def ValidLocal (u : ℝ) (w : Family) : Prop :=
  Legal F.protect F.ratio.val w.2 ∧ F.Tuned w ∧
    ∀ i, ‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val < u

abbrev Local (u : ℝ) := {w : Family // ValidLocal F u w}

theorem measurableSet_validLocal (u : ℝ) : MeasurableSet {w : Family | ValidLocal F u w} := by
  have hl : MeasurableSet {w : Family | Legal F.protect F.ratio.val w.2} :=
    MeasurableSpace.measurableSet_iInf.mpr fun _ => measurableSet_legal _ _
  suffices hc : MeasurableSet {w : Family |
      ∀ i, ‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val < u} from
    hl.inter (F.measurableSet_tuned.inter hc)
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  let S := fun i : Fin n => {x : Fin n → Item |
    ‖(x i).center‖ + F.protect * (x i).last F.ratio.val < u}
  have hs (i) : MeasurableSet (S i) :=
    measurableSet_lt (((Item.measurable_center.comp (measurable_pi_apply i)).norm).add
      (((Item.measurable_last _).comp (measurable_pi_apply i)).const_mul _)) measurable_const
  change MeasurableSet {x : Fin n → Item | ∀ i, x ∈ S i}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter hs

/-- Cost in a cube of fixed diameter, including the empty diagram. -/
def size (w : Family) : ℝ :=
  1 + (w.1:ℝ) + count w.2 + gapRate F.ratio.val * gaps w.2 2

def price (η : ℝ) (w : Family) : ℝ :=
  F.cost^w.1 * markPrice F.ratio.val^(count w.2) * Real.exp (η * size F w)

theorem price_pos (η : ℝ) (w : Family) : 0 < price F η w :=
  mul_pos (mul_pos (pow_pos F.cost_pos _) (pow_pos (markPrice_pos F.ratio.property) _))
    (Real.exp_pos _)

theorem measurable_size : Measurable (size F) := by
  refine measurable_family fun n => ?_
  change Measurable fun x : Fin n → Item => 1 + (n:ℝ) + count x + gapRate F.ratio.val * gaps x 2
  refine (measurable_const.add ((measurable_from_nat (f := fun m : ℕ => (m:ℝ))).comp
    measurable_count)).add ?_
  exact measurable_const.mul (Volume.measurable
    (measurable_pi_iff.mpr fun i => Item.measurable_center.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i => Item.measurable_first.comp (measurable_pi_apply i))
    measurable_const)

theorem measurable_price (η : ℝ) : Measurable (price F η) :=
  (F.diagram.amp_measurable).mul (((measurable_size F).const_mul η).exp)

variable {F} {w : Family} {u η : ℝ}

theorem ValidLocal.unit (hw : ValidLocal F u w) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (i : Fin w.1) :
    radius (w.2 i).center + F.protect * (w.2 i).last F.ratio.val < 1 := by
  have ha := mul_pos (one_pos.trans_le hA) ((w.2 i).last_pos F.ratio_ge)
  linarith only [hw.2.2 i,ha,radius_le_norm (w.2 i).center,hu]

theorem ValidLocal.diameter (hw : ValidLocal F u w) (hA : 1 ≤ F.protect) (hu : u < 1/2) :
    breadth F.ratio.val w.2 ≤ 2 := by
  have hi (i) := hw.unit hA hu i
  refine breadth_le (by norm_num) (fun i => ?_) fun i j => ?_
  · have h := le_mul_of_one_le_left ((w.2 i).last_pos F.ratio_ge).le hA
    linarith only [hi i,h,Current.Multiple.radius_nonneg (w.2 i).center]
  · have hb (k) := mul_pos (one_pos.trans_le hA) ((w.2 k).last_pos F.ratio_ge)
    have h := radius_le_norm ((w.2 i).center - (w.2 j).center)
    linarith only [hw.2.2 i,hw.2.2 j,hb i,hb j,h,hu,norm_sub_le (w.2 i).center (w.2 j).center]

theorem ValidLocal.load_le (hw : ValidLocal F u w) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (hη : 0 ≤ η) : load F.ratio.val F.cost η w ≤ price F η w := by
  have hg : gaps w.2 (breadth F.ratio.val w.2) ≤ gaps w.2 2 :=
    omega_mono (fun i => Item.first_pos _) (hw.diameter hA hu)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hη))
    (F.diagram.pos w).le
  rw [expense,size,Fintype.card_fin]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (gapRate_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
