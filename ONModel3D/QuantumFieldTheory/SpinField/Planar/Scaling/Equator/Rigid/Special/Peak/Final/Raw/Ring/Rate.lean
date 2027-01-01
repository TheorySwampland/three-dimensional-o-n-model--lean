module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From three weighted prices on one angular patch to a common
annular envelope for the localized physical reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

def ready (d : Data) (C K ε a : ℝ) (m : ℕ) : Prop :=
  ∀ R > (0:ℝ), R ≤ 10*d.upper → ∀ u x, Region d.s u R x →
    let P := panel d.t d.s u R d.h x
    let B := Source.Gate.scale d.t d.s u x
    ∀ A, Cost m C K ε (1/40) a B P A →
      Tile.FixedBound P d.F d.w B (Patch.mark P B) A

def rate (s C K a : ℝ) :=
  total s C K a * (10^20)^3 * budget (Profile.span s) C

theorem rate_nonneg (hs : 0 < s) (hc : 1 ≤ C) (hk : 1 ≤ K) (a : ℝ) :
    0 ≤ rate s C K a :=
  mul_nonneg (mul_nonneg (total_pos hs hc hk a) (by positivity)) (budget_pos _ _).le

def bill (d : Data) (C K a u _R : ℝ) (x : Point 2) :=
  K * Final.Moment.mixedScale a (Source.Gate.scale d.t d.s u x) (Source.Gate.width d.s)
    (Profile.span d.s) (1/40) C *
    choice C (length d.s ‖x‖) u (Q d.s x)

theorem bill_nonneg (hc : 1 ≤ C) (hk : 1 ≤ K)
    (h : Region d.s u R x) (a : ℝ) : 0 ≤ d.bill C K a u R x := by
  have hp := zero_lt_one.trans_le hc
  have hK := zero_lt_one.trans_le hk
  have hl := one_pos.trans_le (Profile.span_one h.curve)
  have hw := width_pos h.curve
  have hu := U_pos h.curve.le x u
  have hv := h.variables.choice_pos C
  unfold bill Final.Moment.mixedScale Source.Gate.scale
  positivity

theorem charge (hc : 1 ≤ C) (hk : 1 ≤ K)
    (h : Region d.s u R x) (a : ℝ) (ht : d.t ∈ Icc (0:ℝ) 1) :
    let P := panel d.t d.s u R d.h x
    let B := Source.Gate.scale d.t d.s u x
    R^3 * (Angular.magnitude P * d.bill C K a u R x * P.loss B / P.factor) ≤
      rate d.s C K a * envelope (length d.s R) u := by
  intro P B
  have ht₀ := total_pos h.curve hc hk a
  have h₁ := h.reduction ht hc hk d.h a
  have h₂ := h.amount_bound
  have h₃ := h.variables.compare h.between C
  have he := h.variables.choice_pos C
  let V := choice C (length d.s ‖x‖) u (Q d.s x)
  have hr : weight d.s u R x * V ≤
      (10^20)^3 * (budget (Profile.span d.s) C * envelope (length d.s R) u) := by
    refine (mul_le_mul_of_nonneg_right h₂ he.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₁ he.le).trans ?_)
  · unfold bill P B
    ring
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr ht₀).trans_eq (by unfold rate; ring)

theorem patch_bound :
    ∃ D > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a : ℝ} {m}, 1 ≤ C → 1 ≤ K → 0 < ε → d.ready C K ε a m →
      ∀ {u R x}, R ≤ 10*d.upper → Region d.s u R x →
        let P := panel d.t d.s u R d.h x
        R^3 * |∫ v, P.portion d.F d.w d.ε (Angular.sector d.s d.n R) v| ≤
          D * (rate d.s C K a * envelope (length d.s R) u) := by
  obtain ⟨H,hH,hl⟩ := Tile.local_bound
  obtain ⟨J,hJ,hj⟩ := Angular.sector_bound
  refine ⟨H*J,mul_pos hH hJ,?_⟩
  intro d e C K ε a m hc hk hε hd u R x hr h P
  have hp := Tile.single (h.wide d.t e.thin)
  have hb := hd R h.positive hr u x h _ (h.choice_cost hc hk hε d.t d.h a)
  have hh := hl hp rfl e.law e.space e.bounded e.field e.positive
    (clear e P rfl rfl R) (bill_nonneg hc hk h a) hb (hj hp h.positive h.radial.2 d.n)
  refine (mul_le_mul_of_nonneg_left hh (pow_pos h.positive 3).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (charge hc hk h a e.time)
    (mul_pos hH hJ).le)
  ring

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
