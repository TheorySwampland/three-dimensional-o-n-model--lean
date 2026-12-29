module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Window
import Mathlib.Tactic.Linarith

/-! A sweep in height controls the bottom motion in either pose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

open Arm.Slot (mutual_left charge_nonneg)

variable {S : Finset Sweep.Site → ℝ} {C E T L U : Set ℂ} {r d w q t H : ℝ}

theorem sandwich (hs : Submodular S)
    (he : Sweep.Window E) (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hl : Sweep.Window L) (hu : Sweep.Window U)
    (ha : L ⊆ C \ E) (hb : C ∪ E ⊆ U) (hd : Disjoint U T) :
    debit S E C T ≤ mutualCost S U T - mutualCost S L T := by
  have grow {P Q : Set ℂ} (hp : Sweep.Window P) (hq : Sweep.Window Q)
      (h : P ⊆ Q) (ho : Disjoint Q T) : mutualCost S P T ≤ mutualCost S Q T := by
    have hm := mutual_left S hp (hq.sdiff hp) ht
    rw [union_sdiff_cancel h] at hm
    rw [hm]
    exact le_add_of_nonneg_right
      (charge_nonneg hs (hq.sdiff hp) ht (ho.mono_left sdiff_subset))
  have hm := mutual_left S (hc.sdiff he) he ht
  rw [show C \ E ∪ E = C ∪ E by grind] at hm
  have h₁ := grow hl (hc.sdiff he) ha
    (hd.mono_left (sdiff_subset.trans (subset_union_left.trans hb)))
  have h₂ := grow (hc.union he) hu hb hd
  rw [debit]
  linarith only [hm,h₁,h₂]

def liftBy (H : ℝ) (z : ℂ) : ℂ := ⟨z.re,z.im-H⟩

theorem lift_rigid (H : ℝ) : Front.Rigid (liftBy H) := by
  refine ⟨Complex.mk 0 (-H),1,fun z => ?_⟩
  apply Complex.ext <;> simp [liftBy]
  ring

theorem Scale.push (p : Scale r d w q t H) :
    2*q*r < 16*q/d*((1-d)*r) := by
  have hd := p.margin.1
  have hp := mul_pos p.height p.radius
  rw [div_mul_eq_mul_div,lt_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left p.margin.2 hp.le,hp]

theorem bottom_le (hs : Submodular S) (p : Scale r d w q t H)
    (he : Sweep.Window E) (h : Near r d q t E) :
    debit S (liftBy H ⁻¹' E) (bed r t H) (deep r) ≤
      base S r t (H+16*q/d*((1-d)*r)) - base S r t (H-16*q/d*((1-d)*r)) := by
  have h₀ := p.push
  have hp := mul_pos p.height p.radius
  have hp' : 0 < 16*q/d*((1-d)*r) := by linarith only [hp,h₀]
  have hE {z : ℂ} (hz : liftBy H z ∈ E) : |z.re| < 4*r ∧ 0 < z.im ∧
      |(z.im-H) - t*z.re| ≤ 2*q*r := by
    obtain ⟨hx,hy,hs⟩ := p.central h hz
    change |z.re| < _ at hx
    change _ < z.im - H at hy
    exact ⟨by linarith only [hx,p.half_span.2,p.radius],
      by linarith only [hy,p.radius],hs⟩
  refine sandwich hs (preimage_window (lift_rigid H) he) (window_bed ..)
    (window_deep ..) (window_bed ..) (window_bed ..) ?_ ?_
    (disjoint_left.mpr fun _ hz hu => hz.2.1.not_gt hu.2.2)
  · rintro z ⟨hx,hy,hz⟩
    refine ⟨⟨hx,hy,by linarith only [hz,hp']⟩,?_⟩
    intro ha
    linarith only [hz,h₀,(abs_le.mp (hE ha).2.2).1]
  rintro z (⟨hx,hy,hz⟩ | hz)
  · exact ⟨hx,hy,by linarith only [hz,hp']⟩
  obtain ⟨hx,hy,hu⟩ := hE hz
  exact ⟨hx,hy,by linarith only [h₀,(abs_le.mp hu).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
