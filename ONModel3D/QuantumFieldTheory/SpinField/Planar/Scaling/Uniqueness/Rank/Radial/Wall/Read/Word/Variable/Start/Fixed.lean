module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Advance

import Mathlib.Tactic.Linarith

/-! The first-failure argument selects one bounded two-window
observable whose dyadic records continue indefinitely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State)
open Thermal.Bond.Single.History.Moment (DX)
open Equator.Rigid (Measured)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded
local notation "price" => Read.Word.Start.price
local notation "record" => Read.Word.Start.record

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ : ℝ}

theorem fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 11/4 < ρ) (hA : Advance ν hS f ρ)
    {u : ℕ → ℕ} {Q : FieldLaw 2} (h : Realizes ν S f u Q) :
    ∃ (s : ℕ) (hs : 0 < s) (K γ : ℝ), 8 ≤ s ∧ 0 < K ∧ 1 < γ ∧
      (∀ σ, |bounded ν hS f hs σ| ≤ K) ∧
      ∃ k : ℕ, 0 < price ρ (DX ν (bounded ν hS f hs)) s k ∧
        ∀ j ≥ k, record ρ (DX ν (bounded ν hS f hs)) s j ∧
          γ * price ρ (DX ν (bounded ν hS f hs)) s j ≤
            price ρ (DX ν (bounded ν hS f hs)) s (j+1) := by
  let C := (2:ℝ)^ρ
  let b := (1/2:ℝ)^(11/4:ℝ)
  let γ := (1+C*b)/2
  have hC : 0 < C := Real.rpow_pos_of_pos zero_lt_two _
  have hb : 1 < C*b := by
    change 1 < (2:ℝ)^ρ * (1/2:ℝ)^(11/4:ℝ)
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add zero_lt_two,← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hγ : 1 < γ := by unfold γ; linarith only [hb]
  have hη : γ/C < b := (div_lt_iff₀ hC).mpr (by rw [mul_comm b]; unfold γ; linarith only [hb])
  obtain ⟨K,hK,a,k,ha,hk,hlocal,hcap,hP,hR⟩ := launch hν hS hf hw h hρ
  let B (i j : ℕ) := price ρ (DX ν (bounded ν hS f (h.pos (a i)))) (u (a i)) j
  have ht : Tendsto (u ∘ a) atTop atTop := h.strict.tendsto_atTop.comp ha
  have hG := Read.Word.Start.propagate (B := B) hγ hk hP hR
    (fun c v hc hv hp hr => advance_records hν hS hf hw (by linarith) hA hK
      (zero_lt_one.trans hγ).le hη (fun i => h.pos (a (c i)))
      (ht.comp hc.tendsto_atTop) (fun i => hlocal (c i)) (fun i => hcap (c i)) hv hp hr)
  obtain ⟨i,hi,hpos⟩ := (hG.and (hP.eventually (eventually_gt_atTop 0))).exists
  exact ⟨u (a i),h.pos (a i),K,γ,hlocal i,hK,hγ,hcap i,k i,hpos,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
