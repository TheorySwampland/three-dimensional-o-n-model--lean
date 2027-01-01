module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Marginal

/-! Uniform estimates and readout for the lifted marginal require only the original entries of the selected cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Translation (Tilt Test)
open Translation.Vacuum (average initial)
open Translation.Attach (marked sheet)
open Reference (entries)
open Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] (Z : Tilt A)
    (f : (↥Z.zone → A) → ℝ) {K δ t : ℝ}

variable [Nonempty A] {Y : Finset Site}
    (P : ∀ Y : Finset Site, (↥Y → A) → N W) (law : (↥Z.zone → A) → ℝ)

theorem spread_bound (Y : Finset Site) :
    ∑ w, ‖spread Z P Y w‖ ≤ ∑ p, ‖P Y p‖ := by
  refine (sum_le_sum fun w _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_eq_single_of_mem (fillWord Z Y p) (mem_univ _)]
  · rw [ite_eq_left rfl]
  exact fun i _ hi => by rw [ite_eq_right (Ne.symm hi),norm_zero]

theorem spread_mem (V : Submodule ℝ (N W)) (h : ∀ p, P Y p ∈ V)
    (w : ↥Z.zone → A) : spread Z P Y w ∈ V := by
  refine V.sum_mem fun p _ => ?_
  split
  · exact h p
  exact V.zero_mem

theorem spread_read (hY : Y ⊆ Z.zone) (f₀ : Table.Map W)
    (hp : ∀ p, N.eval W (P Y p) f₀ = marginal Z law Y p) :
    N.eval W (∑ w, termPrice Z 1 t Y w • spread Z P Y w) f₀ =
      ∑ w, termPrice Z 1 t Y w * law w := by
  rw [spread_sum]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,hp,
    marginal,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  refine congrArg (· * law w) ?_
  simp only [termPrice,Pi.one_apply,one_mul]
  exact prod_congr rfl fun i hi => local_direction Z hY w i hi

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
