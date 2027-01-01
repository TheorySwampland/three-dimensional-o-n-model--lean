module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Sparse

/-! Lift the support, graph cost and vacuum of the marginal source into the full assignment coordinates. -/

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
open Translation.Vacuum (average)
open Translation.Attach (marked sheet)
open Reference (entries)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (Z : Tilt A) (P : ∀ Y : Finset Site, (↥Y → A) → N W)
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) {t : ℝ}

open Real (exp)
variable {U : Finset Site} {C : ℝ} {w : W}

structure Presented (U : Finset Site) (C : ℝ) (w : W) : Prop where
  cost : ∀ Y ⊆ U, ∑ p, ‖P Y p‖ ≤ exp θ.val*C^Y.card
  support : ∀ Y ⊆ U, ∀ p (f : Table.Map W), (∀ x, sites x = Y → f x = 0) →
    N.eval W (P Y p) f = 0
  grade : ∀ Y ⊆ U, ∀ p, P Y p ∈ Activation.grade D₀.used Y.card
  empty : ∑ p, P ∅ p = vacuum θ w

namespace Presented

variable {Z P D₀ sites} (h : Presented Z P D₀ sites U C w)

include h in
theorem bound (Y : Finset Site) (hy : Y ⊆ U) :
    ∑ p, |(1 : (↥Z.zone → A) → ℝ) p| * ‖spread Z P Y p‖ ≤ exp θ.val*C^Y.card := by
  simp only [Pi.one_apply,abs_one,one_mul]
  exact (spread_bound Z P Y).trans (h.cost _ hy)

include h in
theorem on_set (Y : Finset Site) (hy : Y ⊆ U) (p : ↥Z.zone → A)
    (f : Table.Map W) (hf : ∀ x, sites x = Y → f x = 0) :
    N.eval W (spread Z P Y p) f = 0 := by
  rw [spread,map_sum,_root_.sum_apply]
  refine sum_eq_zero fun q _ => ?_
  split
  · exact h.support _ hy _ f hf
  rw [map_zero,_root_.zero_apply]

include h in
theorem first :
    ∑ p, (1 : (↥Z.zone → A) → ℝ) p • spread Z P ∅ p = vacuum θ w := by
  rw [spread_sum]
  simpa only [Pi.one_apply,one_smul] using h.empty

include h in
theorem used (l : ℕ) :
    atoms Z 1 U (spread Z P) t l ∈ Activation.grade D₀.used (0+l) := by
  refine atoms_mem Z 1 _ _ (fun Y hy p => ?_) l
  rw [Nat.zero_add]
  exact spread_mem Z P _ (h.grade Y hy) p

end Presented

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
