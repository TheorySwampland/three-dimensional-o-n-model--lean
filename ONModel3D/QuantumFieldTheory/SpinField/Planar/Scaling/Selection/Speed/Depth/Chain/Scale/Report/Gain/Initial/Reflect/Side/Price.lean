module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Definition
import Mathlib.Tactic.Linarith

/-! The initial, terminal and step bounds for either definition of the charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (cellValue)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {f g a : (Site → A) → ℝ}
    {r s l t u M R m : ℕ} {x z : Site} {U : ℝ} {v : Parameters}
    {p q : Letters A} {w w' : Price A} {T : Site → Word A M → Law A}

theorem Side.initial (h : Side v β p w) (hf : Reads (box r) f) (s : ℕ) : w s f ≤ 1 := by
  cases h with
  | @actual ℓ P _ _ _ _ _ _ =>
    exact (integral_mono ((hf.value_bounded P).integrable _) (integrable_const (1:ℝ))
      (fun σ => (hf.value_unit P σ).2)).trans_eq (by simp)
  | fixed _ _ _ => exact hf.expect_le_one p

theorem Side.mean (h : Side v β p w) (hf : Reads (box r) f) (hr : r < s) :
    expect p f ≤ v.H*w s f := by
  cases h with
  | @actual ℓ P _ _ hp _ _ _ =>
    let hg := charged (s := s) (P := P) hf hr le_rfl
    have hi := v.cuts.single hg.pos hg.localize
    rw [smul_zero,hf.value_mean hp] at hi
    exact hi
  | fixed _ _ _ => exact le_mul_of_one_le_left (hf.expect_nonneg p) v.cuts.one

/-- A single pair comparison suffices for both versions of the charge. -/
theorem Side.step (h : Side v β p w) (hf : Reads (box r) f)
    (hi : ∀ a y, f (Spin.carry β a y) = f y)
    (hr : 2*(r+1) ≤ l) (hl : l ≤ s) (hgap : (l:ℝ) ≤ v.d^v.c*s)
    (hU : 0 ≤ U)
    (hp : Real.sqrt (expect p (paired l f)) ≤ v.d^(6*v.g)*U + v.d^(v.a/3)) :
    w s f ≤ v.d^(5*v.g)*U + v.d^(v.a/4) := by
  cases h with
  | @actual ℓ P _ _ hP hc hw _ =>
    have hlocal : Reads (moveBox 0 (box r)) f := by rwa [Wall.zero_box]
    have h₀ := hlocal.localize P (Lift.combine_le ℓ (Nat.lt_succ_self r))
    rw [smul_zero] at h₀
    have h₁ : v.start ≤ width ℓ * (r+1) :=
      (hw.trans (show ℓ ≤ width ℓ by unfold width; omega)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h₂ : 2*(width ℓ*(r+1)) ≤ width ℓ*l := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hr

    have h₃ : ((width ℓ*l:ℕ):ℝ)/(width ℓ*s:ℕ) ≤ v.d^v.c := by
      rw [Nat.cast_mul,Nat.cast_mul,
        mul_div_mul_left _ _ (Nat.cast_pos.mpr (width_pos ℓ) : (0:ℝ) < width ℓ).ne']
      exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s))).mpr hgap
    have hflip (σ : Ω) : cellValue P f (Spin.turn flip σ) = cellValue P f σ :=
      (Spin.given_carry hc flip σ hf.support).trans
        (integral_congr_ae (.of_forall fun y => hi flip y))
    exact v.shell hU h₁ h₂ (Nat.mul_le_mul_left _ hl) h₃ h₀ (fun σ => (hf.value_unit P σ).2)
      ((hf.mirror hP (by omega : r < l) hflip).trans_le hp)
  | fixed _ hR _ =>
    refine (hR hf (by omega : r < l) hi).trans (hp.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (v.rates.weaker (by linarith only [v.rates.gain])) hU)
      (v.rates.weaker (by linarith only [v.rates.allowance]))

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
