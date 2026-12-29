module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.ShellSize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Time
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A finite-arm test gives a comparison with a shifted angular sector integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Side.Sector (armLength farLog)

def ShellBound (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0:ℝ) (1/1000000), ∀ b ∈ Ioc 0 (β/4), ∀ t : ℝ,
    (∫ s in Icc (t-k) (t+k), shellLog S (armLength 8) β b s) ≤
      b ^ (1/8:ℝ) * C +
      b * (C/β * ∫ s in Icc (t-↑(k+1:ℕ)) (t+↑(k+1:ℕ)), farLog S (1/128) β s)

theorem debit_le (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (s : ℝ)
    (hi : IntegrableOn (fun b => 2/b * shellLog S (armLength 8) (2*β) b s)
      (Ioc 0 (2*β/4))) :
    debit S β s ≤ UniqueCFT.Selection.Sector.sumError (2*β/4)
      (shellLog S (armLength 8) (2*β)) s + smallCharge S (2*β) s := by
  have hp : 2*β ∈ Ioo 0 π := ⟨hb.1, by linarith only [hb.2, pi_gt_three]⟩
  have hu : 2*β / 4 ≤ 1 := by linarith only [hp.2,pi_lt_four]
  have ht : 0 < β := by linarith only [hb.1]
  have hx := arc_bound hs he (exp_pos s) hp hu (Side.Sector.armLength_measurable 8)
    (fun b h' => mul_nonneg (by norm_num) (rpow_nonneg h'.1.le _)) hi
  have hz := arc_integrable hs (exp s) β (half_pos ht).le
  rw [debit,ite_eq_left hb]
  change (∫ θ in Ioc 0 (β/2), WingMotion.arc S (exp s) β θ -
    Inner.fullCharge S (exp s) θ) ≤ _
  rw [integral_sub hz (charge_integrable hs _ _)]
  unfold UniqueCFT.Selection.Sector.error at hx
  simp only [UniqueCFT.Selection.Sector.sumError, smallCharge, shellLog,
    show 2*β/2 = β by ring, show 2*β/4 = β/2 by ring] at hx ⊢
  linarith only [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
