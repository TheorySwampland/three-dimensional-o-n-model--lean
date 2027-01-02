module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Price the centered input on the very first revealed box using a probability estimate for its signed marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω} {k : ℕ} {δ H : ℝ}

variable {u : Ω → I} {a η : ℝ}

theorem small (h : Q.Faithful (Kernel.reveal u) k a δ η)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (he : η ≤ 1)
    (f : I → Direction) (hH : 0 ≤ H) (hf : ∀ i, testNorm k a (f i) ≤ H) :
    testNorm k a (Q.law (f ∘ u)) ≤ 3*H := by
  have hc : Q.fare (Kernel.reveal u) k a f ≤ H := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i)
      (Q.charge_nonneg (Kernel.reveal u) i)).trans_eq ?_
    rw [← sum_mul,Model.charge_total,one_mul]
  rw [← Kernel.report_reveal]
  have h₁ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+δ)
  refine (h.bound _ hH hf).trans ?_
  linarith only [h₁, mul_le_mul_of_nonneg_right hd hH, mul_le_mul_of_nonneg_right he hH]

def signal (Q : Model Ω) (u : Ω → I) (f : I → Direction) (i : I) :=
  f i * Q.law 1 - Q.law (f ∘ u)

theorem centered (Q : Model Ω) (u : Ω → I) (f : I → Direction) :
    center Q (f ∘ u) = report (Kernel.reveal u) (signal Q u f) := by
  rw [Kernel.report_reveal]
  rfl

theorem bounded (h : Q.Faithful (Kernel.reveal u) k a δ η)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (he : η ≤ 1)
    (f : I → Direction) (hH : 0 ≤ H) (hf : ∀ i, testNorm k a (f i) ≤ H) (i : I) :
    testNorm k a (signal Q u f i) ≤ 6*H := by
  have h₁ := small h hδ hd he (fun _ => 1) zero_le_one (fun _ => (test_one ..).le)
  have h₂ := small h hδ hd he f hH hf
  unfold signal
  refine (map_sub_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul (hf i) h₁ (apply_nonneg ..) hH)) h₂).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
