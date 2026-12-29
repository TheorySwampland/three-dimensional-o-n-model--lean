module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extend the exposed rectangle by a dyadic collection of blocks and
then send the opposite rectangle to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Rim

variable {S : Finset Sweep.Site → ℝ} {b ν : ℝ}

def Long (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w l h : ℝ, 0 < w → w ≤ l → 0 < h →
    stripCost S w (l+h) - stripCost S w l - h*stripRate S w ∈
      Icc 0 (C*(1+Real.log (1+h/w)))

def SlitBound (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ {q : ℝ}, 0 < q → q ≤ 1/8000 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ {s : ℝ} {A C T : Set ℂ}, 0 < s → Sweep.Window A → Sweep.Window C → Sweep.Window T →
      SlitData q s A C T → charge S A C T ≤ D + 2*G S (ρ*s) (ρ*s/8) (q*(ρ*s))

theorem vertical (hs : SlitBound S) (hp : Rate.Power (G S) (1/8) ν) :
    ∃ K : ℝ, 0 ≤ K ∧ Growth.Vertical S K := by
  obtain ⟨δ,B,hδ,hB,he⟩ := hp
  let q := min δ (1/8000)
  have hq : 0 < q := lt_min hδ (by norm_num)
  have hu : q ≤ 1/8000 := min_le_right ..
  obtain ⟨D,hD,h⟩ := hs hq hu
  refine ⟨D + 2*(B*q^ν),by positivity,?_⟩
  intro s x H A C T hz hh ha hc ht he₁ he₂ he₃ he₄ hac htc
  apply (h hz ha hc ht (Line.vertical hq hu hz hh he₁ he₂ he₃ he₄ hac htc)).trans
  have hr : 0 < ρ*s := by unfold ρ; positivity
  have hsmall : q*(ρ*s) ≤ δ*(ρ*s) :=
    mul_le_mul_of_nonneg_right (min_le_left ..) hr.le
  have hb := he _ _ hr (mul_pos hq hr) hsmall
  rw [mul_div_cancel_right₀ _ hr.ne',show 1/8*(ρ*s) = ρ*s/8 by ring] at hb
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem long_of_slit (h : StripEntropy S b) (hs : SlitBound S)
    (hp : Rate.Power (G S) (1/8) ν) : Long S := by
  obtain ⟨K,hk,hv⟩ := vertical hs hp
  refine ⟨2*K,by positivity,?_⟩
  intro w l h' hw hl hh
  apply Reach.bound h hw (hw.trans_le hl) hh
  intro T _
  exact hv.bound h.submod hk hw hl hh (Reach.window_block ..) (fun _ hz => hz.2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring
end
