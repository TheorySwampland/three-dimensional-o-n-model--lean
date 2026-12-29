module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Transfer the actual annular estimate to the isolated debit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Side.Sector (armLength farLog)

theorem local_iff (f : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => f (t+s)) (Potential.band k) ↔
      IntegrableOn f (Icc (t-k) (t+k)) := by
  have hk : -(k:ℝ) ≤ k := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  rw [Potential.band, ← intervalIntegrable_iff_integrableOn_Icc_of_le hk,
    ← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hk] : t-k ≤ t+k)]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have ht := h.comp_add_left (-t)
    simp only [show -(k:ℝ)- -t = t-k by ring, show (k:ℝ)- -t = t+k by ring,add_neg_cancel_left] at ht
    exact ht
  have ht := h.comp_add_left t
  rwa [show t-k-t = -(k:ℝ) by ring,add_sub_cancel_left] at ht

def CompactShell (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ β ∈ Ioc (0:ℝ) (1/1000000),
    ∀ b ∈ Ioc 0 (β/4), ∀ t : ℝ,
    (∫ s in Icc (t-k) (t+k), shellLog S (armLength 8) β b s) ≤
      b ^ (1/8:ℝ) * C +
      b * (C/β * ∫ s in Icc (t-k) (t+k), farLog S (1/128) β s)

theorem payment (hs : StripEntropy S M) (he : ExteriorDecay S)
    (h : CompactShell S) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β, 2*β ∈ Ioc (0:ℝ) (1/1000000) → ∀ t : ℝ,
      (∫ s in Potential.band k, debit S β (t+s)) ≤
        (2*β) ^ (1/8:ℝ) * (16*C) +
        C * (∫ s in Potential.band k, farLog S (1/128) (2*β) (t+s)) +
        ∫ s in Potential.band k, smallCharge S (2*β) (t+s) := by
  obtain ⟨C,hC,hc⟩ := h k hk
  refine ⟨C,hC,fun β hb t => ?_⟩
  let F := ∫ s in Icc (t-k) (t+k), farLog S (1/128) (2*β) s
  have ht := hb.1
  have ht' : 0 < β := by linarith only [ht]
  obtain ⟨ha,hi,hu⟩ := integrate (T := 2*β/4) (a := t-k) (d := t+k)
    (r := 1/8) (L := C) (K := C/(2*β)*F) (by positivity) (by norm_num)
    (shellLog_measurable hs (Side.Sector.armLength_measurable _) _)
    (fun b h' => shellLog_nonneg _ _ _ h'.1)
    (fun _ hb' => ⟨Side.Sector.shell_integrable_time hs hb hb' _ _,hc _ hb _ hb' t⟩)
  have hdi := debit_integrable hs β t k
  have hj := Head.integrable hs hb t k
  rw [local_iff] at hdi hj
  rw [shift_band,shift_band,shift_band]
  have hl := integral_mono_ae hdi (hi.add hj) (ha.mono fun s hx => debit_le hs he hb s hx)
  rw [integral_add' hi hj] at hl
  refine hl.trans (add_le_add (hu.trans (add_le_add ?_ ?_)) le_rfl)
  · rw [show 2/(1/8:ℝ) = 16 by norm_num, mul_comm 16, mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
      (by linarith only [ht]) (by norm_num)) (by positivity)
  change 2*(2*β/4)*(C/(2*β)*F) ≤ C*F
  refine le_trans (le_of_eq (show 2*(2*β/4)*(C/(2*β)*F) = C*F/2 by field_simp; ring)) ?_
  have hn : 0 ≤ F := integral_nonneg (Side.Sector.farLog_nonneg hs _ hb.1)
  exact half_le_self (mul_nonneg hC hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
