module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A protected cube fits in the same thermal history, so its
moment bound uses the actual row clock at the chosen dyadic scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Encounter (cube_card)
open NonGaussian.Relative (clock)
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget.Geometry (belt)
open Equator.Window.Bridge.Mesh (ends near_end unit)
open Equator.Window.Bridge.Transit (region centers inside room enlarged ambient)

variable {L d m : ℕ}

theorem local_moment (ht : Current.BoundedTwist)
    (hd : L+1 ≤ 2^d) (hm : Odd m) (hm' : 24 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Length.Band) {i R : ℕ} {Λ D : Finset Site} {c : Site}
      (g : Gap c R D) (a b : ↥Λ) (f : Site → ↥Λ), (R:ℝ) * Thermal.m β ≤ 1 →
      (∀ x ∈ belt g, (f x).val = x) →
      16 * (2:ℝ)^(i+d) ≤ g.width * R →
      a.val ∈ ball c R g.low → b.val ∉ ball c R g.high → b.val ∈ move c (box (2*R)) →
      ∀ z ∈ centers g (2^i),
      (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph (Length.in_band β.property).1.le Λ) a b)
        (region L (2^i) z) m ≤
        C * ((R:ℝ)/2^i)^3 * twoPoint (XY.freeState β) (b.val-a.val) * unit (XY.freeState β) (2^i)^m := by
  obtain ⟨C,hC,h⟩ := Mesh.moment ht hm hm'
  let B := (27:ℝ)^(1/24:ℝ) * ((2:ℝ)^d)^3
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C * B^m,by positivity,?_⟩
  intro β i R Λ D c g a b f hmβ hf hr ha hb hy z hz
  obtain ⟨he,he'⟩ := ends g ha hb hy
  have hs := inside g (one_le_pow₀ one_le_two) (room g hd hr) hz
  obtain ⟨o,ho⟩ := enlarged hd i z
  have hw : 2 * (2:ℝ)^(i+d) ≤ g.width*R/8 := by linarith only [hr]
  have hs' : (2:ℕ)^(i+d) ≤ R := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (ambient g hr)
  have hwin := Length.window_mono (Length.in_band β.property) hs' hmβ
  refine (h β (i := i+d) a b f hmβ hwin (fun x hx => hf x (hs hx)) ho le_rfl (ambient g hr)
    he (hw.trans he') ?_).trans ?_
  · intro y hy'
    have hh := near_end g ha hb (J := ∅) (w := 0) (z := y)
      (mem_filter.mpr ⟨hs hy',by simp⟩)
    exact ⟨hw.trans hh.1,hw.trans hh.2⟩
  let S := region L (2^i) z
  let q := (S.card:ℝ) / ((2:ℝ)^(i+d))^3
  have hq : q ≤ 27 := by
    have hh := (card_le_card ho).trans_eq (cube_card ..)
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Nat.cast_le.mpr hh).trans_eq ?_
    push_cast
    ring
  have hq' : 0 ≤ q := by unfold q; positivity
  have hu := unit_pos β (s := 2^(i+d)) (one_le_pow₀ one_le_two)
  have hu' := unit_pos β (s := 2^i) (one_le_pow₀ one_le_two)
  have hg := (Length.Return.Active.band β).twoPoint_nonneg (b.val-a.val)
  have h₁ : q^(1/24:ℝ) * unit (XY.freeState β) (2^(i+d)) ≤ B * unit (XY.freeState β) (2^i) := by
    unfold B
    rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow hq' hq (by norm_num))
      (expand_unit β _ _) hu.le (by positivity)
  have h₂ : (R:ℝ)/2^(i+d) ≤ (R:ℝ)/2^i :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two (by omega))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₂ 3) hC.le) hg) (pow_le_pow_left₀ (by positivity) h₁ m)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
