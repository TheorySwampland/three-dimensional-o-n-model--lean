module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The actual likelihood cutoff transports a small representative modulo constants and lattice translations. Move a full family of directional congruences to the new letter law with four powers to spare. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside expand_crop flow)
open Chain.Scale.Report.Gain.Carrier (lp_localize sharp_translate translated_mean)
open Meet.Restart.Layer (translate)
open StatisticalMechanics (move moveIndex)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Sample)
open UniqueCFT.Report
variable {N s : ℕ} {u : Site}

open Meet (PositiveScale depth)
open Actual.Residual (absorb_nat)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts slim_layers)
open Chain.Scale.Report.Gain.Carrier.Tier (lp_smul)
variable {I : Type} {l : Filter I} {z : I → ℝ}
    {hP : Homogeneous p} {hQ : Homogeneous q}

open Chain.Scale.Report.Gain.Carrier (summed_scale)
open Chain.Scale.Report.Gain.Carrier.Tier (Slim decays_sub)
open Chain.Scale.Report.Gain.Carrier.Contact (summed_canon)
open Actual.Residual (Rep)
variable {u₀ : ℕ} {ε : ℝ} {G : Layers A}

section

variable {P Q : I → Letters A} (hP' : ∀ i, Homogeneous (P i)) (hQ' : ∀ i, Homogeneous (Q i))
include hP' hQ'

set_option maxHeartbeats 1800000 in
theorem transport (hy : PositiveScale l z)
    (hp' : ∀ i L x, 0 < entries (P i) L x) (hq' : ∀ i L x, 0 < entries (Q i) L x)
    (hne : ∀ n ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Chain.Scale.Report.distance n a (P i) (Q i) ≤ z i)
    (hk : 2 ≤ k) (hd : 0 < d) (u m : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ i in l, ∀ {F : Layers A}, Decays (P i) (2*(2*k)) d 1 F →
    Rep (hP' i) (2*k) d (z i^(m+3)) d (z i^(-(u:ℝ))) (summed (P i) F) →
    Rep (hQ' i) k c (z i^m) (d/2) (z i^(-((u+3:ℕ):ℝ)))
      (summed (Q i) (sharpen (P i) (Q i) F)) := by
  obtain ⟨c,hc,hi⟩ := improve (A := A) hy hd (by norm_num : (0:ℝ) < 4) m (u+2)
  have ht := translate_price hP' hQ' hy hp' hq' hne (by omega : 2 ≤ 2*k) hd u (m+3)
  refine ⟨c,hc,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hi,ht,
    absorb_nat hy (by omega : m+2 < m+3) 5] with i hp₀ hs hi ht he F hF hr
  obtain ⟨G,hG,hg⟩ := hr
  have hu := hF.mono (by omega : 2 ≤ 2*(2*k)) le_rfl le_rfl
  have hv := hG.mono (by omega : 2 ≤ 2*(2*k)) le_rfl (pow_le_one₀ hp₀.le hs)
  rw [← Overlap.summed_difference hd hu hv] at hg
  have hf := ht ((decays_sub (by omega) hF hG).mono le_rfl le_rfl
    (show 1+z i^(m+3) ≤ 2 by linarith only [show z i^(m+3) ≤ 1 from pow_le_one₀ hp₀.le hs])) hg
  have ha := sharpen_decays (hp' i) (hq' i) (by omega : 0 < 2*k)
    (hF.mono (by omega : 2*k ≤ 2*(2*k)) le_rfl le_rfl)
  have hb := sharpen_decays (hp' i) (hq' i) (by omega : 0 < 2*k)
    (hG.mono (by omega : 2*k ≤ 2*(2*k)) le_rfl le_rfl)
  rw [sharpen_sub,Overlap.summed_difference hd
    (ha.mono (by omega) le_rfl le_rfl)
    (hb.mono (by omega) le_rfl (mul_le_mul_of_nonneg_left (pow_le_one₀ hp₀.le hs)
      zero_le_two))] at hf
  refine hi (hQ := hQ' i) (by omega)
    ((slim_layers (hq' i) (by omega) hd ha).mono le_rfl (by norm_num)) ?_
  have hw : NormLE (Q i) (2*k) (2*(2*z i^(m+3)))
      (summed (Q i) (sharpen (P i) (Q i) G)) :=
    (slim_layers (hq' i) (by omega) hd hb).whole
  refine (hf.perturb (X := summed (Q i) (sharpen (P i) (Q i) F))
    (δ := 2*(2*z i^(m+3))) ?_ (by omega)).mono
    le_rfl le_rfl (le_trans (le_of_eq (by ring)) he)
  rw [sub_sub_cancel]
  exact hw

end

section

open Adjacent (Error)
variable {P Q : I → Letters A} (hQ' : ∀ i, Homogeneous (Q i))
    {hP' : ∀ i, Homogeneous (P i)} {U : I → Layers A}

theorem error (hy : PositiveScale l z)
    (hp' : ∀ i L x, 0 < entries (P i) L x) (hq' : ∀ i L x, 0 < entries (Q i) L x)
    (hne : ∀ n ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Chain.Scale.Report.distance n a (P i) (Q i) ≤ z i)
    (hU : ∀ k ≥ (2:ℕ), ∃ e > (0:ℝ), ∀ᶠ i in l, Decays (P i) k e 1 (U i))
    (h : Error l z hP' (m+4) (fun i => summed (P i) (U i))) :
    Error l z hQ' m (fun i => summed (Q i) (sharpen (P i) (Q i) (U i))) := by
  apply Error.make
  intro k hk
  obtain ⟨a,ha,hU⟩ := hU (2*(2*k)) (by omega)
  obtain ⟨e,he,b,hb,u,C,_,hv⟩ := h (2*k) (by omega)
  let d := min a (min e b)
  have hd : 0 < d := lt_min ha (lt_min he hb)
  have hd₁ : d ≤ e := (min_le_right ..).trans (min_le_left ..)
  have hd₂ : d ≤ b := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c,hc,ht⟩ := transport hP' hQ' hy hp' hq' hne hk hd u m
  refine ⟨c,hc,d/2,half_pos hd,u+3,?_⟩
  filter_upwards [hU,hv,ht,absorb_nat hy (by omega : m+3 < m+4) C] with i hU hv ht hs
  exact ht (hU.mono le_rfl (min_le_left ..) le_rfl)
    (hv.mono le_rfl hd₁ hs hd₂ le_rfl)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
