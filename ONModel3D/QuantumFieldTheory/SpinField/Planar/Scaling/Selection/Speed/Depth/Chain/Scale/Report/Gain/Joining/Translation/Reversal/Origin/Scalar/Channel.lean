module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Identity

/-! The measured probability of a fixed parent pattern uses one factor for each corresponding child word. All outer cells remain in the normalized measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar

open Finset Filter Reference MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Network Network.Flow
open Joining.Precision (response)
open Joining.Precision.Chart (valuation represents exposed)
open Translation.Interior.Pin (estimate)
open Normalize (total)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m M N : ℕ}
    (K : Word B m → Law B) (p : Word B M)

def test (x : Word B M) : ℝ := if x = p then 1 else 0

def conditional (q : Word (Word B m) M) : ℝ :=
  ∏ i, (K (q i)).mass (p i)

theorem factor (y : Site → Word B m) :
    response K id (test p) y = conditional K p ((box M).restrict y) := by
  simp [response,Law.mean,Law.array,test,conditional,Finset.restrict]

theorem reads : Reads (box M) (response K id (test p)) := by
  refine ⟨Joining.Precision.response_local (J := K) (b := id) _,?_,?_⟩
  · intro y
    rw [factor]
    exact (Law.array (fun i : ↥(box M) => K (y i.val))).positive p |>.le
  intro y
  rw [factor]
  exact (Law.array (fun i : ↥(box M) => K (y i.val))).le_one p

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (T : Tilt (Word B m)) (S : ℂ → Finset Site → ℂ)
    (R : Word (Word B m) M → ℂ → Finset Site → ℂ)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem value (q : Word (Word B m) M) :
    response K id (test p) (Translation.complete (box M) q) = conditional K p q := by
  rw [factor]
  refine congrArg (conditional K p) (funext fun i => ?_)
  change Translation.complete (box M) q i.val = q i
  rw [Translation.complete,dite_eq_left i.property]

theorem channel (h : box M ⊆ T.zone) (z : ℂ) :
    T.mean ∅ (response K id (test p)) z - estimate T S R (response K id (test p)) z =
      ∑ q, (conditional K p q : ℂ) * Translation.Interior.Pin.gap T S R q z := by
  have he := congrFun (Translation.Interior.Pin.identity T S R h (reads K p)) z
  simp only [Pi.sub_apply,Finset.sum_apply,value] at he
  exact he

omit [MeasurableSingletonClass B] in
theorem expanded (z : ℂ) :
    estimate T S R (response K id (test p)) z =
      (∑ q, (conditional K p q : ℂ) * Monomial.touch T (box M) q z *
        total T.zone (R q) z) / total T.zone S z := by
  rw [estimate,total]
  simp only [Monomial.combine,value]
  rw [sum_comm]
  simp only [total,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar
end
