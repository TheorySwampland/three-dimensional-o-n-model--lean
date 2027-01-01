module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Price
import Mathlib.Tactic.Positivity

/-! Construct the original bounded table on an arbitrary finite
support. Only unmarked words contribute to the physical sine array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

variable {τ : ℝ} (g : ∀ i : S, Guard s m i.val τ X.F.protect)
    (y : S → Local X.F u)
open Placement (stack)
open Mark (word)

theorem measurable_plain : MeasurableSet {w : Family | Plain w} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet {w : Fin n → Item | ∀ i, (w i).marks = 0}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i =>
    (Item.measurable_marks.comp (measurable_pi_apply i)) (measurableSet_singleton _))

def measureValue :=
  if ∀ i, Plain (y i).val then
    entry X s m S g y / ∏ i, Slot.price X.F η.val (y i).val
  else 0

theorem measurable_value : Measurable (measureValue X s m S g) := by
  have hm : MeasurableSet {y : S → Local X.F u | ∀ i, Plain (y i).val} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (measurable_subtypeVal.comp
      (measurable_pi_apply i)) measurable_plain)
  refine Measurable.ite hm ((measurable_entry X s m S g).div ?_) measurable_const
  exact Finset.measurable_prod _ fun i _ => (Slot.measurable_price X.F η.val).comp
    (measurable_subtypeVal.comp (measurable_pi_apply i))

theorem exists_table (hd : 0 < Δ) (hη : 0 < η.val) :
    ∃ T : Table.Map (S → Local X.F u), ∀ φ : Mark.Space ℝ →ₗ[ℝ] ℝ, Mark.Agrees φ K Δ →
      Column.Selected.Represents s m S φ T := by
  let t := Real.exp (η.val/Δ)
  have ht : 1 < t := Real.one_lt_exp_iff.mpr (div_pos hη hd)
  have he : t^Δ = Real.exp η.val := by
    unfold t
    rw [← Real.exp_mul,div_mul_cancel₀ _ hd.ne']
  let h := fun i : S => (guard s m i ht X.h.fit.one).some
  obtain ⟨C,hC,hp⟩ := entry_bound X s m S h hd he
  have hb (z : S → Local X.F u) : ‖measureValue X s m S h z‖ ≤ C := by
    rw [measureValue]
    split
    · rename_i hz
      have hd' := prod_pos fun i (_ : i ∈ univ) => Slot.price_pos X.F η.val (z i).val
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hd',div_le_iff₀ hd']
      exact hp z hz
    rw [norm_zero]
    exact hC.le
  refine ⟨Table.ofBound _ (measurable_value X s m S h) C hb,fun φ hφ z hz => ?_⟩
  have hd' := prod_pos fun i (_ : i ∈ univ) => Slot.price_pos X.F η.val (z i).val
  rw [Table.ofBound_apply,measureValue,ite_eq_left hz,mul_div_cancel₀ _ hd'.ne']
  exact entry_eq X s m S h z φ hφ hz

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
