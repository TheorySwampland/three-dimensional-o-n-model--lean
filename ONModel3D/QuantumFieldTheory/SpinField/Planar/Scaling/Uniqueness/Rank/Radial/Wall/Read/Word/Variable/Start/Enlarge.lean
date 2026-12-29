module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Fixed

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed dipole can be recorded using growing inner boxes whose
size divided by the outer mesh tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Bond (State width)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Equator.Rigid (Measured)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded
local notation "price" => Read.Word.Start.price
local notation "record" => Read.Word.Start.record

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ : ℝ}

theorem enlarge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hρ : 0 < ρ) {s k : ℕ} (hs : 0 < s) (hlocal : 8 ≤ s) {K γ : ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hcap : ∀ σ, |bounded ν hS f hs σ| ≤ K)
    (hpos : 0 < price ρ (DX ν (bounded ν hS f hs)) s k)
    (hG : ∀ j ≥ k, record ρ (DX ν (bounded ν hS f hs)) s j ∧
      γ * price ρ (DX ν (bounded ν hS f hs)) s j ≤
        price ρ (DX ν (bounded ν hS f hs)) s (j+1)) :
    ∃ n r : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧ (∀ i, s ≤ r i) ∧
      Tendsto r atTop atTop ∧ (∀ L : ℕ, ∀ᶠ i in atTop, L*r i ≤ n i) ∧
      Tendsto (fun i => (width 1 (n i))^ρ * DX ν (bounded ν hS f hs) (width 1 (n i))) atTop atTop ∧
      ∀ᶠ i in atTop, Active ν ρ K ((2:ℝ)^ρ) (r i) (n i) (bounded ν hS f hs) := by
  let X := bounded ν hS f hs
  let B := price ρ (DX ν X) s
  let R (i : ℕ) := 2^(k+i)*s
  let n (i : ℕ) := 4*R i
  let H (i : ℕ) := (R i:ℝ)^ρ * DX ν X (R i)
  have hmono : StrictMono n := by
    intro i j hij
    have he : (2:ℕ)^(k+i) < 2^(k+j) :=
      (pow_lt_pow_right₀ (by decide : (1:ℕ)<2)) (Nat.add_lt_add_left hij k)
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right he hs) (by decide)
  have hn (i : ℕ) : 0 < n i := by positivity
  have hR (i : ℕ) : width 1 (n i) = R i := by
    simp only [n,width,Nat.cast_mul,Nat.cast_ofNat,one_mul]
    ring
  have hR' (i : ℕ) : (R i:ℝ) = (2:ℝ)^(k+i)*s := by
    simp only [R,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hB (i : ℕ) : γ^i*B k ≤ B (k+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hγ).le).trans
        (hG (k+i) (Nat.le_add_right _ _)).2
  have hHB (i : ℕ) : H i = (s:ℝ)^ρ * B (k+i) := by
    dsimp only [H,B]
    rw [hR',Real.mul_rpow (by positivity) (by positivity),Read.Word.Start.price]
    ring
  have hTB : Tendsto (fun i => B (k+i)) atTop atTop := tendsto_atTop_mono hB
    ((tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hpos)
  have hTH : Tendsto H atTop atTop := by
    change Tendsto (fun i => H i) atTop atTop
    simp only [hHB]
    exact hTB.const_mul_atTop (by positivity)
  let r (i : ℕ) := max s (min ⌊Real.sqrt (R i)⌋₊ ⌊(H i/K)^(1/ρ)⌋₊)
  have hTR : Tendsto (fun i => (R i:ℝ)) atTop atTop := by
    simp only [hR']
    have hT : Tendsto (fun i : ℕ => k+i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hT).atTop_mul_const
      (Nat.cast_pos.mpr hs)
  have hT₁ : Tendsto (fun i => Real.sqrt (R i)) atTop atTop := Real.tendsto_sqrt_atTop.comp hTR
  have hT₂ : Tendsto (fun i => (H i/K)^(1/ρ)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hρ)).comp (hTH.atTop_div_const hK)
  have hTmin : Tendsto (fun i => min ⌊Real.sqrt (R i)⌋₊ ⌊(H i/K)^(1/ρ)⌋₊) atTop atTop :=
    tendsto_atTop.2 fun m => by
      filter_upwards [(tendsto_nat_floor_atTop.comp hT₁).eventually (eventually_ge_atTop m),
        (tendsto_nat_floor_atTop.comp hT₂).eventually (eventually_ge_atTop m)] with i hi hj
      exact le_min hi hj
  have hrEq : ∀ᶠ i in atTop, r i = min ⌊Real.sqrt (R i)⌋₊ ⌊(H i/K)^(1/ρ)⌋₊ := by
    filter_upwards [hTmin.eventually (eventually_ge_atTop s)] with i hi
    exact max_eq_right hi
  refine ⟨n,r,hmono,hn,fun _ => le_max_left ..,tendsto_atTop_mono (fun _ => le_max_right ..) hTmin,
    ?_,?_,?_⟩
  · intro L
    filter_upwards [hrEq,hT₁.eventually (eventually_ge_atTop (L:ℝ))] with i hi hL
    have hsmall : (r i:ℝ) ≤ Real.sqrt (R i) :=
      (Nat.cast_le.mpr (hi.le.trans (min_le_left ..))).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hbig : (L:ℝ)*(r i:ℝ) ≤ R i :=
      (mul_le_mul hL hsmall (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (by rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)])
    have hbig' : L*r i ≤ R i := by exact_mod_cast hbig
    exact hbig'.trans (by unfold n; omega)
  · simpa only [hR,H] using hTH
  · filter_upwards [hrEq,hTH.eventually (eventually_ge_atTop 0)] with i hi hHi
    refine ⟨Stress.Fixed.dependsOn_box_mono (le_max_left ..) (Read.Word.Start.bounded_local hS ν f hs hlocal),
      hcap,?_,?_⟩
    · have hH : 0 ≤ H i/K := div_nonneg hHi hK.le
      have hsmall : (r i:ℝ) ≤ (H i/K)^(1/ρ) :=
        (Nat.cast_le.mpr (hi.le.trans (min_le_right ..))).trans
          (Nat.floor_le (Real.rpow_nonneg hH _))
      have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hsmall hρ.le
      rw [← Real.rpow_mul hH,one_div_mul_cancel hρ.ne',Real.rpow_one] at hle
      have hbase : K*(r i:ℝ)^ρ ≤ H i := by
        rwa [mul_comm,← le_div_iff₀ hK]
      rw [hR,show (2:ℝ)^ρ * (R i:ℝ)^ρ * DX ν X (R i) = (2:ℝ)^ρ * H i by unfold H; ring]
      exact hbase.trans (le_mul_of_one_le_left hHi (Real.one_le_rpow one_le_two hρ.le))
    · intro t ht ht'
      rw [hR,hR'] at ht' ⊢
      exact Read.Word.Start.history hρ (Sharp.antitone hν X) (fun _ => norm_nonneg _) hs
        (hG (k+i) (Nat.le_add_right _ _)).1 t
        ((Nat.cast_le.mpr (le_max_left ..)).trans ht) ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
