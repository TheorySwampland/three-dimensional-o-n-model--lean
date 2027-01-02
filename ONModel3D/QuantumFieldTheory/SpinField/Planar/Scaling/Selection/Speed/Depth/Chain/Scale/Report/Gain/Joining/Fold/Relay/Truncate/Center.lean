module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep both mass factors when returning a truncated centered input to the unnormalized signed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open WordJet.Shield (average)
open UniqueCFT.Report (Law)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Real (exp)
open scoped Classical Topology

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {Q : Model Ω} {p : Law Ω} {F O : Ω → Direction}
    {A B D H M δ ε σ : ℝ} {k j r n : ℕ}

theorem subtract (Q : Model Ω) (F O : Ω → Direction) :
    Q.law (F-O) = Q.law F - Q.law O := by
  simp only [Model.law,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem subtract_center (Q : Model Ω) (F G : Ω → Direction) :
    center Q (F-G) = center Q F - center Q G := by
  funext x
  rw [center,subtract]
  simp only [Pi.sub_apply,center]
  ring

theorem center_cost (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 2 ≤ A^2)
    (h : BoundedJet (baseline Q) k 2 B F)
    (hH : 0 ≤ H) (ho : ∀ i, testNorm k 1 (O i) ≤ H) :
    testNorm k 1 (Q.law (O * center Q F)) ≤ 2*A^2*H*B := by
  have hu := law_cost hA hq (uniform (F := (1 : Ω → Direction))
    (baseline Q) zero_le_one (fun _ => (test_one ..).le))
  have hv := law_cost hA hq (uniform (baseline Q) hH ho)
  have hw := law_cost hA hq h
  have hx := law_cost hA hq (uniform_mul h hH ho)
  have hb := h.nonneg
  rw [center_pair]
  refine (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul hx hu (apply_nonneg ..) (by positivity)))
    ((map_mul_le_mul ..).trans (mul_le_mul hw hv (apply_nonneg ..) (by positivity)))).trans_eq ?_)
  ring

theorem change {G : Ω → Direction}
    (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 2 ≤ A^2)
    (h : BoundedJet (baseline Q) k 2 B (F-G))
    (hH : 0 ≤ H) (ho : ∀ i, testNorm k 1 (O i) ≤ H) :
    testNorm k 1 (Q.law (O * center Q F) - Q.law (O * center Q G)) ≤ 2*A^2*H*B := by
  rw [← subtract,← mul_sub,← subtract_center]
  exact center_cost hA hq h hH ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
