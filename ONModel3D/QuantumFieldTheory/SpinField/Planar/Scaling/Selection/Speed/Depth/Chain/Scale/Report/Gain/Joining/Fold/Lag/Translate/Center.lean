module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the exterior and the same clipped cell simultaneously. The differences of the two one-point factors are estimated before the centering is restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate

open Filter Finset PowerSeries WordJet Reference TreeJet
open Exchange.Lift (view Move)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S : Finset Site} {a : Site} {r η M H B : ℝ}
    {F G O P : (↥S → A) → Direction}
open Relay Relay.Truncate

theorem centered (hf : Tracks a F G) (ho : Tracks a O P)
    (hp : Baseline U s n) (hc : Consistent U s n)
    (h : Move U s n x S k B η) (ha : ‖a‖ ≤ B)
    (hM : 0 < M) (hH : 0 < H) (hη : 0 ≤ η)
    (hF : ∀ y, testNorm k 1 (F y) ≤ M)
    (hG : ∀ y, testNorm k 1 (G y) ≤ M)
    (hO : ∀ y, testNorm k 1 (O y) ≤ H)
    (hA : 0 ≤ r) (hq : (table hp S x).price (Kernel.reveal id) k 2 ≤ r^2) :
    let Q := table hp S x
    testNorm k 1 (Q.law (O * center Q F) - Q.law (P * center Q G)) ≤
      3*((k:ℝ)+1)^2 * M * H * η * r := by
  intro Q
  have h₀ := (hf.mul ho).law hp hc h ha (mul_pos hM hH) (fun y =>
    (map_mul_le_mul ..).trans (mul_le_mul (hF y) (hO y) (apply_nonneg ..) hM.le)) hη
  have h₁ := hf.law hp hc h ha hM hF hη
  have h₂ := ho.law hp hc h ha hH hO hη
  have hu := law_cost hA hq (uniform (F := (1 : (↥S → A) → Direction))
    (baseline Q) zero_le_one (fun _ => (test_one ..).le))
  have hv := law_cost hA hq (uniform (baseline Q) hM.le hG)
  have hw := law_cost hA hq (uniform (baseline Q) hH.le hO)
  have he : Q.law (O * center Q F) - Q.law (P * center Q G) =
      (Q.law (F*O) - Q.law (G*P))*Q.law 1 -
        ((Q.law F - Q.law G)*Q.law O + Q.law G*(Q.law O-Q.law P)) := by
    rw [center_pair,center_pair]
    ring
  rw [he]
  refine (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul h₀ hu (apply_nonneg ..) (by positivity)))
    ((map_add_le_add ..).trans (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul h₁ hw (apply_nonneg ..) (by positivity)))
      ((map_mul_le_mul ..).trans (mul_le_mul hv h₂ (apply_nonneg ..) (by positivity)))))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Translate
end
