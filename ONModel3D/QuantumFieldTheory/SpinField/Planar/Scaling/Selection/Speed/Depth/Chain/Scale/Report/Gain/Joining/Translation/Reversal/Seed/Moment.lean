module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Source

/-! Marginal atom identities suffice for all source moments, even when the outside functional is signed. -/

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

variable {U : Finset Site} (D₀ : Record F W η θ B Z.zone)
    (sites : W → Finset Site) (hs : Measurable sites) (T : Reading W)

theorem marginal_source (hu : U ⊆ Z.zone)
    (hr : ∀ i u, (Z.u i u t).im = 0)
    (hp : ∀ Y ⊆ U, ∀ p, N.eval W (P Y p) (T θ 0) = marginal Z law Y p) :
    HasSum (fun n => (D₀.evaluate T n 0 0
      (D₀.physical (atoms Z 1 U (spread Z P) t) t n n 0 0):ℂ)) (valueAt Z 1 U law t) := by
  refine (sum_initial Z 1 U law t).congr_fun fun n => ?_
  change (N.eval W (D₀.physical (atoms Z 1 U (spread Z P) t) t n n 0 0)
    (T (Acceleration.Start.width D₀.room (max n Z.zone.card) 0) 0):ℂ) = _
  simp only [width_zero,physical,history,↓reduceIte,map_smul,_root_.smul_apply,smul_eq_mul]
  rw [atoms,map_sum,_root_.sum_apply,mul_sum,Complex.ofReal_sum,initialSum]
  refine sum_congr rfl fun Y hy => ?_
  obtain ⟨hY,hc⟩ := mem_powersetCard.mp hy
  rw [spread_read Z P law (hY.trans hu) _ (hp _ hY),mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← hc,← mul_assoc,Complex.ofReal_mul,price_value Z 1 hr,mul_comm]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
