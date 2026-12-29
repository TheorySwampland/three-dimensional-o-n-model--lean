module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical

import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import Mathlib.Tactic.Linarith

/-! Initial dyadic records of the moving dipole, selected from a
realized magnetic sequence using the positive four-point coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Bond (State Observable)
open Thermal.Bond.Single.History.Moment (DX DX_sq)
open Thermal.Dose.Recovery (candidate)
local notation "seedWeight" => Thermal.Reheat.Reconstruction.Moment.weight
open Equator.Rigid (Measured)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded
local notation "price" => Read.Word.Start.price
local notation "record" => Read.Word.Start.record

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

private theorem norm_cap (X : Observable) {K : ℝ} (hK : 0 ≤ K)
    (hX : ∀ σ, |X σ| ≤ K) (t : ℝ) : DX ν X t ≤ K := by
  have hnorm : ‖X‖ ≤ K := (ContinuousMap.norm_le _ hK).mpr
    (fun σ => by simpa only [Real.norm_eq_abs] using hX σ)
  apply le_of_sq_le_sq _ hK
  rw [DX_sq]
  calc
    _ ≤ ∫ _ : SpinConfiguration 2, K^2 ∂ν.toMeasure := by
      apply integral_mono
      · exact ((continuous_resample betaChi (Thermal.Bond.ball t) X).pow 2).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      · exact integrable_const _
      · intro σ
        change resample betaChi (Thermal.Bond.ball t) X σ ^ 2 ≤ K^2
        rw [← sq_abs (resample betaChi (Thermal.Bond.ball t) X σ)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Stiffness.Window.abs_resample_le _ _ _ _).trans hnorm) _
    _ = _ := by simp

theorem launch (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q)
    {ρ : ℝ} (hρ : 11/4 < ρ) :
    ∃ K > (0:ℝ), ∃ a k : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto k atTop atTop ∧
      (∀ i, 8 ≤ u (a i)) ∧
      (∀ i σ, |bounded ν hS f (h.pos (a i)) σ| ≤ K) ∧
      Tendsto (fun i => price ρ (DX ν (bounded ν hS f (h.pos (a i)))) (u (a i)) (k i))
        atTop atTop ∧
      ∀ i, record ρ (DX ν (bounded ν hS f (h.pos (a i)))) (u (a i)) (k i) := by
  classical
  have g := (Thermal.Dose.Sphere.Scale.measured hν hS hf hw h.cluster).1
  obtain ⟨K,hK,hK'⟩ := Read.Word.Start.envelope hν hS hf hw h
  obtain ⟨c,hc,hc'⟩ := Read.Word.Start.lower_seed hν hS hf hw h g
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hc'
  let j (i : ℕ) := i+J
  have hchoose (i : ℕ) : ∃ n, i ≤ n ∧
      (∀ σ, |bounded ν hS f (h.pos n) σ| ≤ K) ∧ 8 ≤ u n ∧
      c * seedWeight (candidate f Q) (j i) ≤
        DX ν (bounded ν hS f (h.pos n)) ((2:ℝ)^(j i)*(u n:ℝ)) := by
    exact ((eventually_ge_atTop i).and (hK'.and
      ((h.strict.tendsto_atTop.eventually (eventually_ge_atTop 8)).and
        (hJ (j i) (Nat.le_add_left J i))))).exists
  choose a ha using hchoose
  let B (i l : ℕ) := price ρ (DX ν (bounded ν hS f (h.pos (a i)))) (u (a i)) l
  have hmax (i : ℕ) : ∃ l ≤ j i, ∀ m ≤ j i, B i m ≤ B i l := by
    obtain ⟨l,hl,hm⟩ := Finset.exists_max_image (Finset.range (j i+1)) (B i)
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    exact ⟨l,Nat.le_of_lt_succ (Finset.mem_range.mp hl),
      fun m h => hm m (Finset.mem_range.mpr (Nat.lt_succ_of_le h))⟩
  choose k hk using hmax
  have he := (Unit.standard hν hS hf hw h).2.1
  have hTj : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i J) tendsto_id
  have hGrowth : Tendsto (fun i => c * ((2:ℝ)^(j i))^(ρ-candidate f Q)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr (he.trans hρ))).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hTj)).const_mul_atTop hc
  have hLower (i : ℕ) : c * ((2:ℝ)^(j i))^(ρ-candidate f Q) ≤ B i (k i) := by
    have hpow : ((2:ℝ)^(j i))^(ρ-candidate f Q) =
        ((2:ℝ)^(j i))^ρ * ((2:ℝ)^(j i))^(-candidate f Q) := by
      rw [← Real.rpow_add (by positivity),sub_eq_add_neg]
    calc
      _ = ((2:ℝ)^(j i))^ρ * (c * seedWeight (candidate f Q) (j i)) := by rw [hpow,Thermal.Reheat.Reconstruction.Moment.weight]; ring
      _ ≤ B i (j i) := mul_le_mul_of_nonneg_left (ha i).2.2.2 (by positivity)
      _ ≤ _ := (hk i).2 _ le_rfl
  have hTB : Tendsto (fun i => B i (k i)) atTop atTop := tendsto_atTop_mono hLower hGrowth
  have hTk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [hTB.eventually (eventually_gt_atTop (((2:ℝ)^m)^ρ*K))] with i hi
    by_contra hm
    have hn := norm_cap (ν := ν) (bounded ν hS f (h.pos (a i))) hK.le (ha i).2.1
      ((2:ℝ)^(k i)*(u (a i):ℝ))
    have hp : ((2:ℝ)^(k i))^ρ ≤ ((2:ℝ)^m)^ρ :=
      Real.rpow_le_rpow (by positivity)
        (pow_le_pow_right₀ one_le_two (le_of_lt (lt_of_not_ge hm))) (by linarith)
    exact (not_le_of_gt hi) (mul_le_mul hp hn (norm_nonneg _) (by positivity))
  exact ⟨K,hK,a,k,tendsto_atTop_mono (fun i => (ha i).1) tendsto_id,hTk,
    fun i => (ha i).2.2.1,fun i => (ha i).2.1,hTB,
    fun i l hl => (hk i).2 l (hl.trans (hk i).1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
