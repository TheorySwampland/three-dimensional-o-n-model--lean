module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Launch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp.Scale

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A test for advancement at a moving record, posed on the actual
bounded dipoles in the same magnetic realization as the readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State width)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Dose.Recovery (candidate)
open Equator.Rigid (Measured)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded
local notation "price" => Read.Word.Start.price
local notation "record" => Read.Word.Start.record

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ : ℝ}

def Advance (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest) (ρ : ℝ) : Prop :=
  ∀ {u t : ℕ → ℕ} {Q : FieldLaw 2} (_h : Realizes ν S f u Q)
    {p : Ultrafilter ℕ} (_ : (p : Filter ℕ) ≤ atTop) (ht : ∀ i, 0 < t i),
    Tendsto t atTop atTop → (∀ L : ℕ, ∀ᶠ i in p, L*t i ≤ u i) →
    ∀ {K M γ : ℝ}, 0 < K → 0 < M →
      (∀ᶠ i in p, Active ν ρ K M (t i) (u i) (bounded ν hS f (ht i))) →
      0 ≤ γ → γ < (1/2:ℝ)^(candidate f Q) →
      ∀ᶠ i in p, γ * DX ν (bounded ν hS f (ht i)) (width 1 (u i)) <
        DX ν (bounded ν hS f (ht i)) (width 2 (u i))

theorem advance_records (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 0 < ρ) (hA : Advance ν hS f ρ)
    {K γ : ℝ} (hK : 0 < K) (hγ : 0 ≤ γ)
    (hη : γ/(2:ℝ)^ρ < (1/2:ℝ)^(11/4:ℝ))
    {t : ℕ → ℕ} (ht : ∀ i, 0 < t i) (hT : Tendsto t atTop atTop)
    (hlocal : ∀ i, 8 ≤ t i) (hcap : ∀ i σ, |bounded ν hS f (ht i) σ| ≤ K)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (hp : Tendsto (fun i => price ρ (DX ν (bounded ν hS f (ht i))) (t i) (v i)) atTop atTop)
    (hr : ∀ i, record ρ (DX ν (bounded ν hS f (ht i))) (t i) (v i)) :
    ∃ i, γ * price ρ (DX ν (bounded ν hS f (ht i))) (t i) (v i) ≤
      price ρ (DX ν (bounded ν hS f (ht i))) (t i) (v i+1) := by
  let N i := 4 * 2^(v i) * t i
  have hpowT := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp hv
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun i => calc
      2^(v i) ≤ 4 * 2^(v i) := by omega
      _ ≤ 4 * 2^(v i) * t i := Nat.le_mul_of_pos_right _ (ht i)) hpowT
  obtain ⟨k,hk,hNk⟩ := strictMono_subseq_of_tendsto_atTop hN
  have hpos (i : ℕ) : 0 < (N ∘ k) i := by
    simp only [N,Function.comp_apply]
    positivity [ht (k i)]
  obtain ⟨l,Q,hl,hL,_,_⟩ := probe_extract hν hS hf (vanishing_reciprocal hNk hpos)
  let m := k ∘ l
  let u := (N ∘ k) ∘ l
  let s := t ∘ m
  let w := v ∘ m
  let hs (i : ℕ) : 0 < s i := ht (m i)
  let X (i : ℕ) := bounded ν hS f (hs i)
  let h : Realizes ν S f u Q := ⟨hNk.comp hl,fun i => hpos (l i),hL⟩
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have htop : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hTm := hk.tendsto_atTop.comp hl.tendsto_atTop
  have hsT : Tendsto s atTop atTop := hT.comp hTm
  have hroom (L : ℕ) : ∀ᶠ i in p, L*s i ≤ u i := by
    filter_upwards [((hpowT.comp hTm).eventually (eventually_ge_atTop L)).filter_mono htop] with i hi
    change L ≤ (2:ℕ)^(w i) at hi
    have h₁ : L ≤ 4 * 2^(w i) := hi.trans (by omega)
    exact Nat.mul_le_mul_right (s i) h₁
  have ha (i : ℕ) : width 1 (u i) = (2:ℝ)^(w i)*(s i:ℝ) := by
    simp only [u,N,m,w,s,Function.comp_apply,width,Nat.cast_mul,Nat.cast_ofNat,one_mul,Nat.cast_pow]
    ring
  have hb (i : ℕ) : width 2 (u i) = (2:ℝ)^(w i+1)*(s i:ℝ) := by
    simp only [u,N,m,w,s,Function.comp_apply,width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,pow_succ']
    ring
  let C := (2:ℝ)^ρ
  have hC : 0 < C := Real.rpow_pos_of_pos zero_lt_two _
  have hPrice : Tendsto (fun i => price ρ (DX ν (X i)) (s i) (w i)) atTop atTop := hp.comp hTm
  have hActive : ∀ᶠ i in p, Active ν ρ K C (s i) (u i) (X i) := by
    filter_upwards [(hPrice.eventually (eventually_ge_atTop (K/C))).filter_mono htop] with i hi
    refine ⟨Read.Word.Start.bounded_local hS ν f (hs i) (hlocal (m i)),hcap (m i),?_,?_⟩
    · rw [ha,Real.mul_rpow (by positivity) (by positivity)]
      calc
        _ ≤ (C * price ρ (DX ν (X i)) (s i) (w i)) * (s i:ℝ)^ρ :=
          mul_le_mul_of_nonneg_right (by rw [mul_comm C]; exact (div_le_iff₀ hC).mp hi) (by positivity)
        _ = _ := by unfold Read.Word.Start.price; ring
    · intro a hlo hhi
      rw [ha] at hhi ⊢
      exact Read.Word.Start.history hρ (Sharp.antitone hν (X i)) (fun _ => norm_nonneg _)
        (hs i) (hr (m i)) a hlo hhi
  have he := (Unit.standard hν hS hf hw h).2.1
  have hq : γ/C < (1/2:ℝ)^(candidate f Q) := hη.trans_le
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he.le)
  obtain ⟨i,hi⟩ := (hA h htop hs hsT hroom hK hC hActive (div_nonneg hγ hC.le) hq).exists
  rw [ha,hb,div_mul_eq_mul_div,div_lt_iff₀ hC] at hi
  refine ⟨m i,?_⟩
  have hpow : ((2:ℝ)^(w i+1))^ρ = C * ((2:ℝ)^(w i))^ρ := by
    rw [pow_succ',Real.mul_rpow (by positivity) (by positivity)]
  change γ * price ρ (DX ν (X i)) (s i) (w i) ≤ price ρ (DX ν (X i)) (s i) (w i+1)
  simp only [Read.Word.Start.price,hpow]
  nlinarith only [mul_le_mul_of_nonneg_left hi.le (show 0 ≤ ((2:ℝ)^(w i))^ρ by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
