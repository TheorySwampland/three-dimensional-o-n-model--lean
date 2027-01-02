module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Segment
import Mathlib.Tactic.Positivity

/-! Propagate an odd input at its absolute free first moment. The uniform bound on the input is spent only on the small ring residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset WordJet TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {V : Kernel Ω I}
    {a : Equiv.Perm I} {k : ℕ} {r δ χ : ℝ} {f : I → Direction}

theorem point (hc : Expense.Contracts Q T V a χ) (hf : Expense.Signed f k a)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (o : J) :
    testNorm k r (Q.predict T V k r δ f o) ≤
      (χ+4*δ)*Q.average T V (fun i => testNorm k r (f i)) o := by
  have hb := map_add_le_add (testNorm k r)
    (Q.predict T V k r δ f o-Q.plain T V f o) (Q.plain T V f o)
  rw [sub_add_cancel] at hb
  rw [add_comm χ,add_mul]
  exact hb.trans (add_le_add (Q.predict_change T V hd hu k r f o) (hc.plain hf r o))

attribute [local instance] Ring.finite
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)

variable {A : Type} [Fintype A] {S : Finset Site} {K M η ω : ℝ}

theorem Segment.local_mass {Q : Model (↥S → A)} {Y T : Ring A S} {f : Y.Out → Direction}
    (h : Segment Q k r δ η Y T χ ω M)
    (hχ : 0 ≤ χ) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hf : Expense.Signed f k (Y.action halfTurn))
    (hK : 0 ≤ K) (hb : ∀ i, testNorm k r (f i) ≤ K) :
    T.charge.mass k r (Q.predict T.kernel Y.kernel k r δ f) ≤
      (χ+4*δ)*(M*Y.charge.mass k r f + η*K) := by
  have h₁ := h.average f K hK hb
  refine le_trans (T.charge.mean_mono (fun o => point (r := r) h.odd hf hd hu o)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁
    (add_nonneg hχ (mul_nonneg (by positivity) hd)))
  simp only [Scalar.Charge.mean,mul_sum,mul_left_comm (χ+4*δ),le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
