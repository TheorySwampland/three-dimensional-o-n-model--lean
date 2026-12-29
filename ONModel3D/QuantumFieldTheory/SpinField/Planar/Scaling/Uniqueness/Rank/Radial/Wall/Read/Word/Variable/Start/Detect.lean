module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Fitted

import Mathlib.Tactic.Linarith

/-! A positive exterior response of the fixed dipole yields heat
records, and these records cover all sufficiently large radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State D width Recovers)
open Thermal.Bond.Single.Germ (mixedCov Beyond)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Infrared (Dipole)
open Equator.Rigid (Measured)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded
local notation "raw" => Read.Word.Start.raw

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
  {s : ℕ} {ρ ρ' : ℝ} {p : Ultrafilter ℕ} {A : Dipole}

theorem detect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (htop : (p : Filter ℕ) ≤ atTop)
    (hs : 0 < s) (hA : A.Admissible) (hOut : A.Outside) (hρ : 0 < ρ) (hρ' : ρ < ρ')
    (hD : Tendsto (fun i => (width 1 (u i))^ρ * DX ν (bounded ν hS f hs) (width 1 (u i))) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hPair : ∀ᶠ i in p,
      c * DX ν (bounded ν hS f hs) (width 1 (u i)) ≤
        mixedCov ν (raw ν hS f hs)
          (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => width 1 (n i) ^ ρ' * D ν (width 1 (n i))) atTop atTop := by
  open Thermal.Bond.Single.Germ Thermal.Bond.Single.Outer in
  have hWord : InteriorWord (raw ν hS f hs) :=
    (sample_word hS (probeUnit ν S f) (reciprocal s hs) seed_windows.inner.admissible).center ν
  have hBeyond : Beyond A := fun x hx => hOut x (by linarith)
  have hDX : ∀ᶠ i in p, (u i:ℝ)^(-ρ) ≤ DX ν (bounded ν hS f hs) (width 1 (u i)) := by
    filter_upwards [(hD.eventually (eventually_ge_atTop 1)).filter_mono htop] with i hi
    have hU : 0 < (u i:ℝ) := Nat.cast_pos.mpr (h.pos i)
    have hwidth : 0 < width 1 (u i) := by rw [width,one_mul]; positivity
    have hle : width 1 (u i) ≤ u i := by rw [width,one_mul]; linarith
    have hpow := Real.rpow_le_rpow hwidth.le hle hρ.le
    have hDnonneg : 0 ≤ DX ν (bounded ν hS f hs) (width 1 (u i)) := norm_nonneg _
    rw [Real.rpow_neg hU.le,inv_eq_one_div,div_le_iff₀ (Real.rpow_pos_of_pos hU _),mul_comm]
    exact hi.trans (mul_le_mul_of_nonneg_right hpow hDnonneg)
  have hLower : ∃ᶠ i in atTop,
      c*(u i:ℝ)^(-ρ) ≤ mixedCov ν (raw ν hS f hs)
        (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A) :=
    ((hDX.and hPair).mono (fun _ hi => (mul_le_mul_of_nonneg_left hi.1 hc.le).trans hi.2)).frequently.filter_mono htop
  obtain ⟨k,hk,hT⟩ := Thermal.Bond.Single.Germ.detect hν hS hf h hWord
    hA hBeyond hc hρ hρ' hLower
  exact ⟨u ∘ k,h.strict.comp hk,hT⟩

theorem recovers_of_response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) (htop : (p : Filter ℕ) ≤ atTop)
    (hs : 0 < s) (hA : A.Admissible) (hOut : A.Outside) (hρ : 11/4 < ρ) (hρ' : ρ < ρ') (h₃ : ρ' < 3)
    (hD : Tendsto (fun i => (width 1 (u i))^ρ * DX ν (bounded ν hS f hs) (width 1 (u i))) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hPair : ∀ᶠ i in p,
      c * DX ν (bounded ν hS f hs) (width 1 (u i)) ≤
        mixedCov ν (raw ν hS f hs)
          (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A)) :
    Recovers ν hS f :=
  Read.Word.Start.recovers_of_growth hν hS hf hw (hρ.trans hρ') h₃
    (detect hν hS hf h htop hs hA hOut (by linarith) hρ' hD hc hPair)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
