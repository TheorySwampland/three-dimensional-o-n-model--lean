module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Transverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The information of the two private panels is small whenever
the transverse kernel between their possible sites is small. The
weak-field and volume hypotheses concern only the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Prediction (mem_observedSites observedSites)
open Thermal.Dose (arm arm_nonneg)
open Current.Twist (transverse)
open Equator.Window.Ramp
open Equator.Window.Bridge (Calibration exponent expense expense_one Limited)
open Equator.Prior.Sheet (Thin cube_mono)
open Stress.Fixed (exterior)
open UniqueCFT.Entropy (cmi)

variable {μ : Channel.State} {D C ν Q m : ℝ} {c d : Site} {Λ : Finset Site}
    {o : ↥Λ} {f : ↥Λ → ℝ} {R : ℕ}

structure Wing (o : ↥Λ) (f : ↥Λ → ℝ) (m : ℝ) (R : ℕ) (c : Site) : Prop where
  away : o.val ∉ move c (box (40*R))
  weak : ∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → f i ≤ m
  room : move c (box (40*R)) ⊆ Λ

def Suppressed (f : ↥Λ → ℝ) (R : ℕ) (c d : Site) (p : ℝ) :=
  ∀ i j : ↥Λ, i.val ∈ move c (box (4*R)) → j.val ∈ move d (box (4*R)) →
    transverse Λ f i j ≤ arm betaChi (box (2*R)) 0 ^ 2 * p

theorem Wing.near (a : Calibration μ D C ν) (hc : Wing o f m R c) (hR : 1 ≤ R)
    (he : energy μ m (80*R) ≤ 1) :
    Near μ Λ f (fun t => 2*D * Window.Prediction.magnetic μ t) C ν ((2*D)^2) m (2*R) c :=
  ⟨(doubled a).profile,fun _ ht => field_upper a he (ht.trans (by omega)),
    (Window.Prediction.volume a.free _ _).le,
    (cube_mono (by omega)).trans hc.room,fun i h => hc.weak i (cube_mono (by omega) h)⟩

theorem cross (a : Calibration μ D C ν) (l : ℕ) (hQ : 0 ≤ Q) :
    ∀ᶠ t : ℝ in atTop, ∀ {Λ : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {m : ℝ} {R : ℕ}
      {c d : Site} {S : Finset Site} {L Y : Panel},
      Isolated o f → ∀ hf : 0 ≤ f, 1 ≤ R → energy μ m (80*R) ≤ 1 →
      Wing o f m R c → Wing o f m R d → 12*(R:ℝ) + 1 < dist c d →
      o.val ∈ S → S ⊆ Λ → Thin S Q → L.Fits (move c (box (4*R))) (t^l) →
      Y.Fits (move d (box (4*R))) (t^l) → Suppressed f R c d (1 / t^(exponent l 1)) →
      cmi (White.H (graphLaw (ghost betaChi_pos.le o hf) (exterior 0)) (boxSum μ (2*R)))
        L.read (truth S) Y.read ≤ 1/t := by
  filter_upwards [prices (doubled a) l hQ,eventually_ge_atTop (1:ℝ)] with t h ht
  obtain ⟨n,H,hn,hh,hs,hcost⟩ := h
  intro Λ o f m R c d S L Y hi hf hR he hc hd hcd ho hS hK hL hY hT
  let p := 1 / t^(exponent l 1)
  let G := fun r => 2*D * Window.Prediction.magnetic μ r
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := exponent l 1) ht) |>.trans (by norm_num)
  have hdist : 6*((2*R:ℕ):ℝ)+1 < dist c d := by push_cast; linarith only [hcd]
  have hv : Limited ∅ (t^l) := ⟨by simp,fun _ => by simpa using (pow_nonneg (zero_le_one.trans ht) l)⟩
  have hsub {x : Site} : move x (box (4*R)) ⊆ move x (box (2*(2*R))) := cube_mono (by omega)
  have hl : 2 ≤ 256 * expense C n ^ 2 := by
    have := one_le_pow₀ (n := 2) (expense_one a.profile.one hn)
    linarith only [this]
  have hu : arm betaChi (box (2*R)) 0 ^ 2 ≤ G (2*R)^2 :=
    pow_le_pow_left₀ (arm_nonneg betaChi_pos.le (Critical.mem_box_norm.mpr (by simp)))
      ((doubled a).upper _) _
  have hq (i j : ↥Λ) (hx : i.val ∈ move c (box (4*R))) (hy : j.val ∈ move d (box (4*R))) :
      (NonGaussian.Bridge.Prediction.misses (ghost betaChi_pos.le o hf) (observedSites Λ S) i j).toReal ≤
        256 * expense C n^2 * G (2*R)^2 * p := by
    refine (misses_transverse hi hf ((mem_observedSites Λ S o).mpr ho) i j).trans ?_
    refine (mul_le_mul_of_nonneg_left (hT i j hx hy) zero_le_two).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hl hu (sq_nonneg _) (by linarith only [hl])) hp
  have h := ghost_information_of_weights a.free o hf (hc.near a hR he) (hd.near a hR he)
    (by omega) hn (by positivity) hs hdist ho hS hQ (fun h => Equator.Prior.Sheet.root_sum hK
      (by omega) h) hL hsub hY hsub hv (by simp) (by simp) (by simp) hh hp hp' hq (exterior 0)
  simpa only [White.labels,image_empty,union_empty] using h.trans hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block
end
