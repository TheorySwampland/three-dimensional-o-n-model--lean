module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Integral.Transfer
import Mathlib.Tactic.Linarith

/-! The two tip scales and the full display may be paid by one common nonnegative function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral

open Real Set Filter MeasureTheory
open Tip (angleOf bend)
open Strong.Hinge (Paid Priced Average zone)
open Latitude (widths)
open scoped Topology NNReal ENNReal

variable {r u v l w L t X A B C h δ : ℝ} {e : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open Pivot.Tent (chip)

theorem toll (ha : Average (Paid x M (chip L/2) (4*(chip L)^4)) A)
    (hb : Average (Paid x M t (Pivot.Tent.width L)) B)
    (hu : |u| ≤ 1/100) (hv : |v| ≤ 1/100) (e : Bool) :
    Receipt (fun r c => Toll x M (sign e (reading u r)) (sign e (reading v r)) L t c c)
      (4*A+2*B) := by
  obtain ⟨f,hf,h₁,hf'⟩ := both ha hu
  obtain ⟨g,hg,h₂,hg'⟩ := both ha hv
  obtain ⟨q,hq,h₃,hq'⟩ := both hb hv
  refine ⟨fun r => f r + g r + q r,(hf.add hg).add hq,?_,?_⟩
  · change (∫ r in widths, (f + g) r + q r) ≤ _
    rw [integral_add (hf.add hg) hq]
    simp only [Pi.add_apply]
    rw [integral_add hf hg]
    linarith only [h₁,h₂,h₃]
  filter_upwards [hf',hg',hq'] with r hr hs ht
  have hv' := add_nonneg hr.1 hs.1
  obtain ⟨a,a'⟩ := hr.2.get e (show f r ≤ f r + g r + q r from
    le_add_of_nonneg_right hs.1 |>.trans (le_add_of_nonneg_right ht.1))
  obtain ⟨b,b'⟩ := hs.2.get e (show g r ≤ f r + g r + q r from
    le_add_of_nonneg_left hr.1 |>.trans (le_add_of_nonneg_right ht.1))
  exact ⟨add_nonneg hv' ht.1,a,a',b,b',ht.2.get e (le_add_of_nonneg_left hv')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral
end
