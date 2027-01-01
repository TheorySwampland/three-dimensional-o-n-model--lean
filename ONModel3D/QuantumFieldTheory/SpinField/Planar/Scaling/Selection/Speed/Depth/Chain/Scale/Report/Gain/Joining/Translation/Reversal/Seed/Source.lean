module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Atoms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restore

/-! Integrate any external observation before summing the microscopic assignments. The proof never conditions on the root output. -/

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

variable (U : Finset Site) (law : (↥Z.zone → A) → ℝ)

def valueAt (t : ℝ) : ℂ :=
  ∑ w, (law w:ℂ) * ((f w:ℂ) * sheet Z t U w)

theorem sum_initial (t : ℝ) : HasSum (initialSum Z f U law t) (valueAt Z f U law t) := by
  have hv : valueAt Z f U law t =
      ∑ Y ∈ U.powerset, ∑ w, (law w:ℂ) * ((f w:ℂ) *
        (∏ i ∈ Y, Translation.Vacuum.initial Z t i) w) := by
    rw [valueAt,sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sheet,prod_one_add,Finset.sum_apply,mul_sum,mul_sum]
  rw [hv]
  refine (hasSum_sum (s := U.powerset) (fun Y _ => hasSum_ite_eq' Y.card
    (∑ w, (law w:ℂ) * ((f w:ℂ) * (∏ i ∈ Y, Translation.Vacuum.initial Z t i) w)))).congr_fun fun n => ?_
  rw [initialSum,powersetCard_eq_filter,sum_filter]

theorem value_entries (t : ℝ) :
    valueAt Z f U (entries Z.base Z.zone) t =
      average Z ((fun w => (f w : ℂ)) * sheet Z t U) := rfl

variable (D₀ : Record F W η θ B X) (T : Reading W)
    (ξ : Finset Site → (↥Z.zone → A) → N W)

theorem observed_source (h : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ U, ∀ w, N.eval _ (ξ Y w) (T θ 0) = law w) :
    HasSum (fun n => (D₀.evaluate T n 0 0
      (D₀.physical (atoms Z f U ξ t) t n n 0 0):ℂ)) (valueAt Z f U law t) :=
  (sum_initial Z f U law t).congr_fun (source_value Z f U ξ T D₀ law h he)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
