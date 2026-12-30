module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From one mirror through a cell centre to the entire outer wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open MeasureTheory Filter
open NonGaussian Stress.Fixed Stress.Fixed.Construction
open Displacement (inBox_bounded mirror_antitone)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {X : Observable} {r : ℕ}

theorem Wall.zero_box (r : ℕ) : StatisticalMechanics.move 0 (box r) = box r := by
  ext z
  simp

theorem Wall.Local.center (h : Wall.Local 0 r X) : DependsOn X (box r : Set Site) := by
  simpa only [Wall.zero_box] using h.support

theorem Wall.Local.cost_eq (h : Wall.Local 0 r X) (hr : 0 < r) :
    Wall.cost 0 r X = prediction X r := by
  rw [Wall.cost,Wall.zero_box,Wall.positive_prediction hr h.bounded h.nonneg]
  rfl

namespace Mirror

theorem unit (ν : ProbabilityMeasure Ω) (hp : ∀ σ, 0 ≤ X σ) (hu : ∀ σ, X σ ≤ 1) (k : ℕ) :
    Shell.mirror ν X k ≤ 1 := by
  unfold Shell.mirror
  rw [Real.sqrt_le_iff]
  refine ⟨zero_le_one,?_⟩
  exact (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (hp _) (hp _))
    (integrable_const (1:ℝ)) (.of_forall fun _ =>
      (mul_le_of_le_one_right (hp _) (hu _)).trans (hu _))).trans_eq (by simp)

/-- A bound at just one cell-centred mirror is sufficient. Its
distance handles all closer mirrors by the chosen high power. -/
theorem shell {g A c : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hg : 0 < g) (hA : 0 < A) (hc : 0 < c) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ δ > (0:ℝ),
    ∀ {d U : ℝ}, 0 < d → d ≤ δ → 0 ≤ U →
    ∀ {r h L : ℕ} {X : Observable}, r₀ ≤ r → 2*r ≤ h → h ≤ L →
      (h:ℝ)/L ≤ d^c → Wall.Local 0 r X → (∀ σ, X σ ≤ 1) →
      Shell.mirror ν X h ≤ d^(6*g)*U + d^(A/3) →
      Wall.cost 0 L X ≤ d^(5*g)*U + d^(A/4) := by
  let p := (A/2)/c
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨C,hC,htr⟩ := Shell.transfers hν Current.bounded_twist hp
  obtain ⟨r₁,htr⟩ := eventually_atTop.mp htr
  obtain ⟨δ,hδ,_,hfee⟩ := wall_gain hg hA (by positivity : 0 ≤ 2*C)
  refine ⟨max 1 r₁,le_max_left _ _,δ,hδ,?_⟩
  intro d U hd hd' hU r h L X hr hh hL hratio hx hu hm
  have hr₀ : 0 < r := (le_max_left _ _).trans hr
  have hL₀ : 0 < L := by omega
  have hl : 0 < (L:ℝ)^p := by positivity
  let Y := d^(6*g)*U + d^(A/3)
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hp' : (h:ℝ)^p ≤ (L:ℝ)^p * d^(A/2) := by
    have ht := Real.rpow_le_rpow (show 0 ≤ (h:ℝ)/L by positivity) hratio hp
    rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hd.le,
      show c*p = A/2 by unfold p; field_simp,div_le_iff₀ hl,mul_comm] at ht
    exact ht

  have hstart : prediction X r ≤ 1 := Wall.prediction_sup hr₀
    ⟨X,hx.bounded,hx.center⟩ (fun σ => (abs_of_nonneg (hx.nonneg σ)).trans_le (hu σ))
  have hi : (r:ℝ)^p * prediction X r ≤ (L:ℝ)^p * d^(A/2) :=
    (mul_le_of_le_one_right (by positivity) hstart).trans
      ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega : r ≤ h)) hp).trans hp')
  have hbound (k : ℕ) (_ : 2*r ≤ k) (hk : k ≤ L) :
      (k:ℝ)^p * Shell.mirror ν X k ≤ (L:ℝ)^p * (d^(A/2)+Y) := by
    rw [mul_add]
    rcases le_total k h with he|he
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hl.le hy)
      exact (mul_le_of_le_one_right (by positivity) (unit ν hx.nonneg hu _)).trans
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr he) hp).trans hp')
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) hp)
      ((mirror_antitone hν (inBox_bounded ν hx.bounded hx.center) (by omega : r ≤ h) he).trans hm)
      (Shell.mirror_nonneg ..) hl.le
  have hw := htr r ((le_max_right _ _).trans hr) L (hh.trans hL) X hx.bounded hx.center
    _ (by positivity : 0 ≤ (L:ℝ)^p * (d^(A/2)+Y)) hbound
  rw [(hx.extend (by omega : r ≤ L)).cost_eq hL₀]
  refine le_trans ?_ (hfee d hd hd' U hU)
  apply le_of_mul_le_mul_left _ hl
  refine hw.trans ((mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC.le).trans ?_)
  change _ ≤ (L:ℝ)^p * (2*C*(d^(A/2)+Y))
  linarith only [mul_nonneg hC.le (mul_nonneg hl.le hy)]

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
