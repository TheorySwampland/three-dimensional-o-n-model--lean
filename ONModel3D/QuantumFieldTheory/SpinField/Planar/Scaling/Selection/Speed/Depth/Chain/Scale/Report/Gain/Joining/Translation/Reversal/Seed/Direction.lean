module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Point
import Mathlib.Tactic.Positivity

/-! At a fixed real parameter the menu has a bounded direction, including the base point. No differentiability of a quotient is required. -/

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

omit [Fintype A] in
theorem initial_real (h : ∀ i u, (Z.u i u t).im = 0)
    (i : Site) (w : ↥Z.zone → A) : (Translation.Vacuum.initial Z t i w).im = 0 := by
  unfold Translation.Vacuum.initial
  split
  · exact h _ _
  exact Complex.zero_im

def direction (t : ℝ) (i : Site) (w : ↥Z.zone → A) := (Translation.Vacuum.initial Z t i w).re / t

omit [Fintype A] in
theorem direction_value (h : ∀ i u, (Z.u i u t).im = 0) (i : Site) (w : ↥Z.zone → A) :
    (↑(t * direction Z t i w) : ℂ) = Translation.Vacuum.initial Z t i w := by
  by_cases ht : t = 0
  · subst t
    simp [Translation.Vacuum.initial,Z.zero]
  rw [direction,mul_div_cancel₀ _ ht]
  exact Complex.ext rfl ((initial_real Z h i w).symm)

omit [Fintype A] in
theorem direction_bound (h : Z.Disk δ K) (ht : |t| < δ) (i : Site) (w : ↥Z.zone → A) :
    |direction Z t i w| ≤ K := by
  by_cases hz : t = 0
  · simpa [direction,hz] using h.price
  rw [direction,abs_div,div_le_iff₀ (abs_pos.mpr hz)]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold Translation.Vacuum.initial
  split
  · rename_i hi
    simpa using h.bound i (w ⟨i,hi⟩) (t:ℂ) (by simpa using ht)
  rw [norm_zero]
  exact mul_nonneg h.price (abs_nonneg _)

def termPrice (t : ℝ) (Y : Finset Site) (w : ↥Z.zone → A) :=
  f w * ∏ i ∈ Y, direction Z t i w

omit [Fintype A] in
theorem price_value (h : ∀ i u, (Z.u i u t).im = 0)
    (Y : Finset Site) (w : ↥Z.zone → A) :
    (↑(t^Y.card * termPrice Z f t Y w):ℂ) =
      (f w : ℂ) * (∏ i ∈ Y, Translation.Vacuum.initial Z t i) w := by
  rw [termPrice,mul_left_comm,← prod_const,← prod_mul_distrib,
    Complex.ofReal_mul,Complex.ofReal_prod,Finset.prod_apply]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ => direction_value Z h i w)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
