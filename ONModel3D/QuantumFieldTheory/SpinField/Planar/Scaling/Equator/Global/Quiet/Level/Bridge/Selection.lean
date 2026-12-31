module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select both endpoints jointly. The first endpoint also pays
the short change of background, or the two ends of the strong
slit. The second endpoint pays only the terminal series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Filter MeasureTheory Biarc Wing Wing.Collar
open Strong.Hinge (Priced)
open Pivot.Tent (arm)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H} {l l₀ δ t C b ε : ℝ}

local notation "ν" => (volume.restrict launch)

def allowance (C l : ℝ) := 10^95*(C+1)*Wing.weight l

theorem allowance_pos (hc : 0 ≤ C) (hl : l ∈ Ioc (0:ℝ) 1) : 0 < allowance C l := by
  have hh := weight_pos hl
  unfold allowance
  positivity

theorem draw_strip (h : Size l₀ δ t l) (hc : 0 ≤ C) (hp : Priced X M l₀ δ C) :
    ∃ p ∈ sample, ∃ v u, ArmBills X M t l C p v ∧
      Amount X M t (l/100) C p.1 u ∧
      ENNReal.ofReal (9*u) + Wing.cost v ≤ ENNReal.ofReal (allowance C l) := by
  obtain ⟨d,_,hd⟩ := short_duration
  obtain ⟨v,hv,_,hi⟩ := sample_bills h hc hp hd
  have hl := h.small.1
  have hs : l/100 ∈ Ioc (0:ℝ) l := ⟨by positivity,by linarith only [hl]⟩
  obtain ⟨u,hm,ha,hu⟩ := receipt hd (show (0:ℝ) ∈ Biarc.small from ⟨le_rfl,by norm_num⟩)
    (h.shrink hs) hc hp
  have hw := weight_pos h.unit
  have hw' := weight_pos (h.shrink hs).unit
  have he : (∫⁻ p, ENNReal.ofReal (9*u p) + Wing.cost (fun n => v n p) ∂ν) ≤
      ENNReal.ofReal (allowance C l/4) := by
    have hh : AEMeasurable (fun p => ENNReal.ofReal (9*u p)) ν :=
      (aemeasurable_const.mul hm).ennreal_ofReal
    rw [lintegral_add_left' hh]
    refine (add_le_add hu hi).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),allowance]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hw,mul_nonneg hc hw.le,mul_le_mul_of_nonneg_left (weight_mono hs.1 hs.2 h.unit.2) hc])
  obtain ⟨p,hp',⟨hv',ha'⟩,hh⟩ := draw (div_pos (allowance_pos hc h.unit) (by norm_num))
    (hv.and ha) he
  rw [show 4*(allowance C l/4) = allowance C l by ring] at hh
  exact ⟨p,hp',_,_,hv',ha'.left,hh⟩

theorem draw_gate (h : Size l₀ δ t l) (hc : 0 ≤ C) (hp : Priced X M l₀ δ C)
    (w : Width l b δ) (hε : ε ∈ Icc (0:ℝ) l) :
    ∃ p ∈ sample, ∃ v β, ArmBills X M t l C p v ∧ Bill X M l b β ∧ Regular β (-p.1) ∧
      ENNReal.ofReal (3*ε) + ENNReal.ofReal (β (-p.1)+β (-p.1)) + Wing.cost v ≤
        ENNReal.ofReal (allowance C l) := by
  obtain ⟨d,_,hd⟩ := short_duration
  obtain ⟨v,hv,_,hi⟩ := sample_bills h hc hp hd
  have hw := weight_pos h.unit
  have h₁ := hε.1
  obtain ⟨β,γ,hβ,hm,ha,hu⟩ := regular_bill hd
    (show (0:ℝ) ∈ Biarc.small from ⟨le_rfl,by norm_num⟩) h₁
    (by positivity : 0 ≤ 10^18*C*Wing.weight l) (w.display_cost hp hc h)
  have he : (∫⁻ p, ENNReal.ofReal (row γ p) + Wing.cost (fun n => v n p) ∂ν) ≤
      ENNReal.ofReal (allowance C l/8) := by
    rw [lintegral_add_left' hm.ennreal_ofReal]
    refine (add_le_add hu hi).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),allowance]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hw,mul_nonneg hc hw.le,hε.2,length_weight h.unit])
  obtain ⟨p,hp',⟨hv',ha'⟩,hh⟩ := draw (div_pos (allowance_pos hc h.unit) (by norm_num))
    (hv.and ha) he
  refine ⟨p,hp',_,β,hv',hβ,ha'.1,?_⟩
  have hj := (add_le_add ha'.2.2 le_rfl).trans hh
  have hpos := allowance_pos hc h.unit
  have ht := add_le_add hj hj
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 4*(allowance C l/8)) (by positivity),
    show 4*(allowance C l/8)+4*(allowance C l/8) = allowance C l by ring] at ht
  refine le_trans ?_ ht
  rw [add_add_add_comm (ENNReal.ofReal (3*ε) + _) _ _ _]
  refine add_le_add ?_ (le_add_of_nonneg_right bot_le)
  have hn := hβ.nonneg (-p.1)
  have hn' := hβ.nonneg (-p.2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h₁,hn'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
