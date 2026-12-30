module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Actual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every late accepted pair on the axis supplies all the required translates, including a fixed forward shift of the underlying trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Carrier.Spin.Drive (Along)
open NonGaussian (betaChi)
open Real

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {b : ℕ} {r : Route A (Word A b)}
    {η κ : ℝ} {e : A ≃ A} {l l₀ : Filter ℕ} {w : ℕ → ℝ}

theorem moving_of_along {p : ℕ → ℤ → Letters A} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Meet.PositiveScale l w)
    (h : Along l w fun n j => Witness ν r η κ e (p n j) (p n (j+1))) (m : ℕ) :
    Opening.Moving ν r η κ e l w m p := by
  apply window_ready hν
  intro C hC L
  have ht : Tendsto (fun s : Test w L => s.1.1) (sample l w m L) l :=
    tendsto_comap.comp (first l w m L)
  have hb : ∀ᶠ s in sample l w m L, w s.1.1 ^ (2*m) ≤ s.2 :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h)
  filter_upwards [ht.eventually (h (L+C*(1+↑(2*m:ℕ)))),ht.eventually hw.large,
    ht.eventually hw.pos,hb] with s he hl hp hb j hj
  have hs := log_le_log (pow_pos hp _) hb
  rw [Real.log_pow] at hs
  have h₀ : 1-log s.2 ≤ (1+↑(2*m:ℕ))*Meet.window w s.1.1 := by
    unfold Meet.window at hl ⊢
    linarith only [hs,hl,Nat.cast_nonneg (α := ℝ) (2*m)]
  rw [← add_assoc]
  apply he
  refine (Nat.cast_le.mpr (Int.natAbs_add_le _ _)).trans ?_
  rw [Nat.cast_add,add_mul,mul_assoc]
  exact add_le_add s.1.2.property (hj.trans (mul_le_mul_of_nonneg_left h₀ hC.le))

theorem moving_of_actual {p : ℕ → Letters A} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Meet.PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop)
    (h : ∀ᶠ i in l₀, Witness ν r η κ e (p i) (p (i+1))) (t m : ℕ) :
    Opening.Moving ν r η κ e l w m (fun n => Report.layers p (n+t)) := by
  have hw' : Meet.PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  exact moving_of_along hν hw' (Carrier.Spin.Drive.Along.actual
    (P := fun i j => Witness ν r η κ e (p i) (p j)) h hw hr hl ht t) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
