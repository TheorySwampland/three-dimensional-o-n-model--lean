module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Jet
import Mathlib.Tactic.Ring

/-! Read any finite signed table against the actual menu. The law can include an external measurement before averaging the root letters. -/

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

variable (U : Finset Site) (ξ : Finset Site → (↥Z.zone → A) → N W) (T : Reading W)
    (D₀ : Record F W η θ B X)

def atoms (t : ℝ) (n : ℕ) : N W :=
  ∑ Y ∈ U.powersetCard n, ∑ w, termPrice Z f t Y w • ξ Y w

def initialSum (law : (↥Z.zone → A) → ℝ) (t : ℝ) (n : ℕ) :=
  ∑ Y ∈ U.powersetCard n, ∑ w, (law w:ℂ) * ((f w : ℂ) * (∏ i ∈ Y, Translation.Vacuum.initial Z t i) w)

theorem source_value (law : (↥Z.zone → A) → ℝ) (h : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ U, ∀ w, N.eval _ (ξ Y w) (T θ 0) = law w) (n : ℕ) :
    (D₀.evaluate T n 0 0 (D₀.physical (atoms Z f U ξ t) t n n 0 0):ℂ) =
      initialSum Z f U law t n := by
  change (N.eval W (D₀.physical (atoms Z f U ξ t) t n n 0 0) (T (Acceleration.Start.width D₀.room (max n X.card) 0) 0):ℂ) = _
  simp only [width_zero,physical,history,↓reduceIte,map_smul,_root_.smul_apply,
    smul_eq_mul,atoms,map_sum,_root_.sum_apply,mul_sum,Complex.ofReal_sum,initialSum]
  refine sum_congr rfl fun Y hY => ?_
  obtain ⟨hy,hn⟩ := mem_powersetCard.mp hY
  refine sum_congr rfl fun w _ => ?_
  rw [he Y hy,← hn,← mul_assoc,Complex.ofReal_mul,price_value Z f h,mul_comm]

theorem source_eq (t : ℝ) (n : ℕ) :
    initialSum Z f Z.zone (entries Z.base Z.zone) t n =
      atSource Z (fun w => (f w:ℂ)) t n := by
  refine sum_congr rfl fun Y _ => ?_
  change ∑ w, _ = ∑ w, (entries Z.base Z.zone w : ℂ) *
    (((fun w => (f w:ℂ)) * ∏ i ∈ Y, Translation.Vacuum.initial Z t i) w)
  exact sum_congr rfl fun _ _ => rfl

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
