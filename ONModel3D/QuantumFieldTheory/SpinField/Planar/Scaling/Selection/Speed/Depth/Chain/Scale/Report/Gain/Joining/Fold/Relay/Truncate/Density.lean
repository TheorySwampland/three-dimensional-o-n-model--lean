module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Read the whole signed table against its real law and estimate any finite-order observation by the second moment. -/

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

def baseline (Q : Model Ω) : Law Ω := ⟨Q.base,Q.positive,Q.total⟩

theorem charge_id (Q : Model Ω) : Q.charge (Kernel.reveal id) = Q.base := by
  funext i
  simp [Model.charge,Model.mass,Kernel.reveal]

theorem density_cost (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 2 ≤ A^2) :
    BoundedJet (baseline Q) k 2 A (Q.tilt (Kernel.reveal id)) := by
  refine ⟨hA,?_⟩
  rw [Model.price,moment,charge_id] at hq
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Q.positive i).le) hq
  dsimp only
  rw [abs_of_nonneg (apply_nonneg ..)]
  exact pow_le_pow_left₀ (apply_nonneg ..) (le_add_of_nonneg_left zero_le_one) _

theorem law_cost (hA : 0 ≤ A) (hq : Q.price (Kernel.reveal id) k 2 ≤ A^2)
    (h : BoundedJet (baseline Q) k 2 B F) :
    testNorm k 1 (Q.law F) ≤ A*B := by
  have he : Q.law F = average univ (baseline Q).mass
      (fun i => Q.tilt (Kernel.reveal id) i * F i) := by
    have hv := Q.measured (Kernel.reveal id) F
    rw [Kernel.report_reveal,Function.comp_id,charge_id] at hv
    simpa only [average,baseline,mul_assoc] using hv
  rw [he]
  exact ((density_cost hA hq).product (r := 1) h).average_le

theorem uniform (p : Law Ω) (hH : 0 ≤ H) (h : ∀ i, testNorm k 1 (F i) ≤ H) :
    BoundedJet p k 2 H F :=
  Moment.uniform p _ hH fun i => (abs_of_nonneg (apply_nonneg ..)).trans_le (h i)

theorem uniform_mul (h : BoundedJet p k 2 B F)
    (hH : 0 ≤ H) (ho : ∀ i, testNorm k 1 (O i) ≤ H) :
    BoundedJet p k 2 (B*H) (F*O) := by
  refine ⟨mul_nonneg h.nonneg hH,?_⟩
  have hb := h.bound
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg H))
  rw [Law.mean,Law.mean,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,← mul_pow,Pi.mul_apply,abs_of_nonneg (apply_nonneg ..),
    abs_of_nonneg (apply_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..)
    ((map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_left (ho i) (apply_nonneg ..))) _)
    (p.positive i).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
