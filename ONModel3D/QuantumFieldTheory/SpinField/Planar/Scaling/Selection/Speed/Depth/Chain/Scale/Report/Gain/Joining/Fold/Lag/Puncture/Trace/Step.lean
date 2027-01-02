module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Step
import Mathlib.Tactic.Positivity

/-! The antisymmetric price on a long segment uses both first moments and the lower-order area. Uniform norms are absent from the leading term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset Real WordJet PowerSeries TreeJet
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Wedge (area previous)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {V : Kernel Ω I} {D : Scalar.Charge I}
    {k n : ℕ} {r δ M K χ η : ℝ} {f : I → Direction}
    {e : Group3 → Equiv.Perm I} {H : Fin 2 → J → ℝ} {F G : Fin 2 → I → Direction}

theorem plain (hχ : 0 ≤ χ) {a : Equiv.Perm I} (hc : Expense.Contracts Q T V a χ)
    (ho : ∀ o, 0 < Q.charge T o) (hf : Expense.Signed f n a)
    (h : Q.fare V n r f ≤ M) :
    Q.fare T n r (Q.plain T V f) ≤ χ*M := by
  unfold Model.fare
  refine (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hc.plain hf r o) (ho o).le).trans ?_
  simp_rw [mul_left_comm (Q.charge T _) χ]
  rw [← mul_sum,Wedge.average Q T V ho]
  exact mul_le_mul_of_nonneg_left h hχ

theorem step (hχ : 0 ≤ χ) (hc : Expense.Contracts Q T V (e halfTurn) χ)
    (hm : Mode Q T V D e H η) (ho : ∀ o, 0 < Q.charge T o)
    (hr : 0 < r) (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hn : n ≤ k)
    (hf : Expense.Colored e k F) (hg : Expense.Colored e k G)
    (hM : 0 ≤ M) (hF : ∀ i, D.mass n r (F i) ≤ M) (hG : ∀ i, D.mass n r (G i) ≤ M)
    (i : Fin 2) (hf' : Q.fare V n r (F i) ≤ K) (hg' : Q.fare V n r (G i) ≤ K) :
    let E := (n+1:ℝ)*(η*M)
    area Q T n r (Q.predict T V k r δ (F i)) (Q.predict T V k r δ (G i)) ≤
      2*(E*(χ*K)+(χ*K+E)*E) + 10*previous Q V n r (F i) (G i) := by
  obtain ⟨b,hb⟩ := series hm hr hM hF (fun _ h => Wedge.coefficient hf (h.trans hn))
  obtain ⟨c,hc'⟩ := series hm hr hM hG (fun _ h => Wedge.coefficient hg (h.trans hn))
  exact (Wedge.transfer Q T V ho hd hu hn _ _).trans (add_le_add (Wedge.collapse
    (plain hχ hc ho (Wedge.signed hf hn i) hf')
    (plain hχ hc ho (Wedge.signed hg hn i) hg') (hb i) (hc' i)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
