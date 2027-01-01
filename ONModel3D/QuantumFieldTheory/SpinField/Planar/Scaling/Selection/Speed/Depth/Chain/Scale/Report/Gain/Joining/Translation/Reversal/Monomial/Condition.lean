module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Pin

/-! Expand an arbitrary local observable into word assignments, keeping every touched price inside the original marked numerator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}

variable [Fintype A]

def conditioned (M : Finset Site) (p : ↥M → A) (t : ℂ) :=
  ∑ x, (pin T M p x : ℂ) * sheet T t (T.zone \ M) x

theorem split_numerator (hM : M ⊆ T.zone) (hf : Reads M F) (t : ℂ) :
    Normalize.numerator T F t =
      ∑ p : ↥M → A, ((F (Translation.complete M p) : ℂ) * touch T M p t) * conditioned T M p t := by
  change (∑ x, (entries T.base T.zone x:ℂ) *
    (Attach.marked T F x * sheet T t T.zone x)) = _
  simp only [conditioned,mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (forgetWord T M x) (mem_univ _)]
  · have h : F (Translation.complete M (forgetWord T M x)) = F (Translation.complete T.zone x) :=
      (complete_eq hf.support (Translation.complete T.zone x)).symm
    rw [pin,ite_eq_left rfl,h,Attach.marked,split_sheet T hM]
    ring
  intro p _ hp
  rw [pin,ite_eq_right (Ne.symm hp),Complex.ofReal_zero,zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
