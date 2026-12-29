module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Unit

/-! Both endpoint weights and marked sites fit in the enlarged
panel. A unit sample pays for a mark after restoring one clock. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Current.Twist.Row.Aperture.Chosen (depth mark box_room box_in)
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ

namespace Convert

theorem region_inside (V : Annulus) (j : ℕ) :
    Contact.region V j ⊆ block (corner (j+depth V+2)) (j+depth V+2) := by
  refine (box_in (box_room V j)).trans ?_
  simpa only [Nat.add_sub_cancel] using
    (outside (show 2 ≤ j+depth V+2 by omega))

theorem ends_le {j v : ℕ} (h : j ≤ v) : ends (N := N) j ≤ ends v := by
  intro x
  have hs := box_in (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  simp only [ends,Current.Twist.Row.Aperture.Chosen.weight]
  split
  · rename_i hx
    simp [hs hx]
  · exact zero_le

theorem tube_sub (V : Annulus) (i j : ℕ) (r : ↥(box N) → ℝ) :
    tube V i j r ⊆ strip V (j+depth V+2) i r := by
  rintro y ⟨hy,hz⟩
  have hx := region_inside V j hy
  have hsub : Contact.region V j ⊆ Contact.region V (j+depth V+2) := by
    unfold Contact.region
    exact box_in (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  exact ⟨⟨hsub hy,hz⟩,(Prediction.mem_observedSites ..).mpr hx⟩

theorem mark_le (V : Annulus) (j N : ℕ) :
    mark V j ≤ (fun x => ENNReal.ofReal (clock ν (j+depth V+2)) *
      sample τ (j+depth V+2) N x) := by
  intro x
  by_cases hx : x.val ∈ Contact.region V j
  · have hh : x ∈ disk (j+depth V+2) N :=
      (Prediction.mem_observedSites ..).mpr (region_inside V j hx)
    have hp := Clock.clock_pos τ (j+depth V+2)
    simp only [mark,Current.Twist.Row.Aperture.Chosen.weight,ite_eq_left hx,sample,standard,ite_eq_left hh]
    rw [← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne',ENNReal.ofReal_one]
  · simp only [mark,Current.Twist.Row.Aperture.Chosen.weight,ite_eq_right hx]
    exact zero_le

end Convert

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
