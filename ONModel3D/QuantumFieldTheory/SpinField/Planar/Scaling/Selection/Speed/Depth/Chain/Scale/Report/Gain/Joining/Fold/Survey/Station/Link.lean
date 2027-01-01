module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Compose

/-! Identify the true adjacent finite table with the joint tape, retaining all sites for the next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Trace (Local Buffered Strict)
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch tape)
open Carrier.Tier (Route)
open Meet.Taylor (table)
open scoped Classical

variable {F A : Type}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {V I O W W' : Finset Site} {p : Letters F} {n : ℕ} {c D : ℝ}

variable {z : Letters (F × A)} {q : Letters A} {K : F → Law A}

omit [Nonempty A] in
theorem output (h : Trace.Link K p z q) (hp : Strict p) (V : Finset Site) :
    (table p hp V).bind (batch K) = table q (h.next_strict hp) V := by
  ext y
  exact congrFun (congrFun h.output V) y |>.symm

omit [MeasurableSingletonClass A] in
theorem one (h : Trace.Link K p z q) (hp : Strict p) (hD : 0 ≤ D)
    (hn : 16 ≤ n) (hz : Trace.ScreenAt z c D)
    (hi : Buffered I W n) (hw : W ⊆ V) (ho : O ⊆ V) (he : Disjoint W O) :
    ∃ R : Kernel (Trace.Pattern A V) (Trace.Pattern F V),
      Local W R.mass ∧ Accurate (table p hp V) K R I O (V.card*(D*Real.exp (-(c*n)))) := by
  have hf := hz n hn
  unfold Trace.Fees at hf
  rw [h.both] at hf
  obtain ⟨R,hR,ha⟩ := adjacent (table p hp V) K n (hf V) hi hw ho he
  refine ⟨R,hR,weaken ha ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hi.subset.trans hw)))
    (mul_nonneg hD (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
