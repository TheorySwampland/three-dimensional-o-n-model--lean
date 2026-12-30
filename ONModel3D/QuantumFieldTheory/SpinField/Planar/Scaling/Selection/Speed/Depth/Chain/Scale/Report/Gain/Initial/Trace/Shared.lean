module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Thin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Rate

/-! Choose the logarithmic horizon after both screening rates are fixed. A single selection threshold works for physical and stationary words. -/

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
open Reflect.Readout (Separated)
open Real NonGaussian

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m M : ℕ} {η α D d ε y : ℝ}

theorem mixed_rates (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {η α D : ℝ}, η ≤ δ → 0 < α → 0 < D → ∀ M : ℕ, ∃ u : Rate ν η M,
      ∀ᶠ d in 𝓝[>] (0:ℝ), Fits (u.whole d) α D := by
  obtain ⟨δ,C,a,hδ,hC,ha,hs⟩ := screening hν
  refine ⟨δ,hδ,fun {η α D} hη hα hD M => ?_⟩
  let b := max (max 1 ((6*(M:ℝ)+1)/α)) (max ((6*(M:ℝ)+1)/a) ((log 8 + 1)/log 2))
  have hb : 1 ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : 6*(M:ℝ)+1 ≤ α*b := by
    rw [mul_comm α]
    exact (div_le_iff₀ hα).mp ((le_max_right _ _).trans (le_max_left _ _))
  have h₁ : 6*(M:ℝ)+1 ≤ a*b := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : log 8 + 1 ≤ log 2 * b := by
    rw [mul_comm]
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨⟨roundUp b,fun d => C*(1+(roundUp b d:ℝ))^2*exp (-(a*(roundUp b d:ℝ))),
    ⟨b+1,by linarith only [hb],round_linear hb⟩,round_grows hb,
    (close_to_zero one_pos).mono fun _ hd => round_reaches h₂ hd.1 hd.2.le,
    (round_grows hb 16).mono fun _ hd => hs hη _ hd,round_small hb ha hC h₁⟩,?_⟩
  filter_upwards [round_grows hb 16,round_small hb hα hD h₀ 1] with d hg hd
  refine ⟨hg,?_⟩
  change D*exp (-(α*(roundUp b d:ℝ))) ≤ d^(6*(M:ℝ))
  rw [Nat.cast_one,one_mul] at hd
  have hv : 1 ≤ (1+(roundUp b d:ℝ))^2 := one_le_pow₀
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  apply le_trans _ hd
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hv) (Real.exp_pos _).le).trans
    (le_mul_of_one_le_left (by positivity) one_le_two)

theorem Rate.whole_guarded (u : Rate ν η M) (r : Route A (Word A m)) (d : ℝ) :
    Guarded .volume ν (u.whole d) r := by
  have h : ∀ᶠ _x in (pure () : Filter Unit), Guarded .volume ν (u.whole d) r := by
    apply eventually_guarded (b := fun _ => .volume) (w := fun _ => u.whole d)
    intro F B _ _ _ _ _ _ _ _
    refine Eventually.of_forall fun _ => ⟨?_⟩
    intro z z' _ _ P _ _ T S hg hS J hJ
    have ht : T.card ≤ (u.whole d).k :=
      (card_le_card hg.subset).trans (Nat.cast_le.mp (hS.trans (Nat.le_ceil _)))
    exact (risk_mono (fun _ _ hx => lt_of_le_of_lt ht hx)).trans
      (SparseAt.full z z' _ _ _ _ J hJ)
  exact h

def testMode (M : ℕ) (ε d : ℝ) := Mode.annulus d (ε/40) ((quota M:ℝ)+1)

theorem Rate.thin_guarded (u : Rate ν η M) (hν : IsFreeBoundaryState betaChi ν)
    (hy : 0 < y) (hy' : y ≤ 1/30) (hε : 0 < ε) (r : Route A (Word A m)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Guarded (testMode M ε d) ν (u.thin y ε d) r := by
  apply eventually_guarded (w := u.thin y ε) (b := testMode M ε)
  intro F B _ _ _ _ _ _ _ _
  have hw := selection (A := F × B) hν u (show 0 < ε/20 by positivity)
  filter_upwards [close_to_zero one_pos,hw,mark_small hy',
    stationary_selection (A := F × B) u hε] with d hd hs he hc
  refine ⟨?_⟩
  intro z z' hz hz' P hP hn T S hg hS
  have ht := rpow_pos_of_pos hd.1 (5*y)
  have ht' := rpow_le_one hd.1.le hd.2.le (show 0 ≤ 5*y by positivity)
  have h := sparse_of_selection (hc z hz) (hs z' hz') hP hn hg hS ht ht' he
  rw [add_halves] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
