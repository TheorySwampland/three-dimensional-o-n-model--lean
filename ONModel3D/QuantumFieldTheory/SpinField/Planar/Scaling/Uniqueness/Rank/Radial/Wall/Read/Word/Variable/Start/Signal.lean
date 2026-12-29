module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Detect

import Mathlib.Tactic.Linarith

/-! The strong wall limit of a fixed updated dipole reads the
uncorrected original dipole against any positive exterior witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Bond (State Magnetic width ball dipole strong_pair exterior_pair box_subset_ball mem_ball radius_sample)
open Thermal.Bond.Single (predicted vector)
open Thermal.Bond.Single.Barrier.Compact (StrongOn from_strong)
open Thermal.Bond.Single.Germ (mixedCov)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Infrared (Dipole)
open scoped Topology InnerProductSpace

local notation "bounded" => Read.Word.Start.bounded
local notation "raw" => Read.Word.Start.raw

variable {ν : State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
  {r n s : ℕ} {A : Dipole} {p : Ultrafilter ℕ}

private theorem sample_outside (hS : IsRawField S) (hn : 0 < n) (hA : A.Outside) :
    DependsOn (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal n hn) A)
      (ball (width 1 n) : Set Site)ᶜ := by
  intro σ τ he
  refine Thermal.Infrared.sample_congr hS _ _ A fun x hx => hA _ ?_
  have hb : x ∈ ball (width 1 n) := by
    by_contra h
    exact hx (he x h)
  refine (Collision.norm_le_radius _).trans ?_
  change radius (fun j => (reciprocal n hn).val * (x j:ℝ)) ≤ 1
  rw [radius_sample hn,div_le_iff₀ (Nat.cast_pos.mpr hn),one_mul]
  have hwidth : width 1 n ≤ (n:ℝ) := by rw [width,one_mul]; linarith only [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  exact (mem_ball.mp hb).le.trans hwidth

private theorem pair_source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : 0 < s) (h₈ : 8 ≤ s) (hn : 0 < n) (hroom : 2*(s:ℝ) < width 1 n)
    (hA : A.Outside) :
    ⟪Thermal.Bond.Single.Barrier.Compact.Variable.source ν n (bounded ν hS f hs),Thermal.Bond.pair ν hS f A (reciprocal n hn)⟫_ℝ =
      (DX ν (bounded ν hS f hs) (width 1 n))⁻¹ *
        mixedCov ν (raw ν hS f hs) (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal n hn) A) := by
  let Y := Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal n hn) A
  have hY := sample_outside (ν := ν) (f := f) hS hn hA
  have hf : ∀ σ η, Y (fillRegion (ball (width 1 n)) σ η) = Y σ :=
    fun σ η => hY fun x hx => dite_eq_right hx
  have hb : DependsOn Y (box s : Set Site)ᶜ :=
    hY.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (box_subset_ball hroom)))
  have hc : Thermal.Infrared.center ν (raw ν hS f hs) = raw ν hS f hs := by
    have he : ∫ σ, raw ν hS f hs σ ∂ν.toMeasure = 0 := Thermal.Infrared.integral_center _ _
    simp only [Thermal.Infrared.center,he,ContinuousMap.const_zero,sub_zero]
  rw [Thermal.Bond.Single.Barrier.Compact.Variable.source,real_inner_smul_left]
  congr 1
  rw [predicted,vector,Thermal.Bond.pair,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.coe_mk]
  change (∫ σ, Y σ * resample betaChi (ball (width 1 n)) (bounded ν hS f hs) σ ∂ν.toMeasure) = _
  simp_rw [mul_comm (Y _)]
  rw [← exterior_pair hν (ball (width 1 n)) (bounded ν hS f hs) Y hf,
    Read.Word.Start.pair_eq hν hS f hs h₈ Y hb,mixedCov,hc]

theorem signal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Realizes ν S f u Q) (htop : (p : Filter ℕ) ≤ atTop)
    (hs : 0 < s) (h₈ : 8 ≤ s) {v : Magnetic Q}
    (hv : StrongOn hS f h.pos p (fun i => Thermal.Bond.Single.Barrier.Compact.Variable.source ν (u i) (bounded ν hS f hs)) v)
    (hA : A.Outside) (hpos : 0 < ⟪v,dipole A (integrableWords_of_limit h.limit)⟫_ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ i in p,
      c * DX ν (bounded ν hS f hs) (width 1 (u i)) ≤
        mixedCov ν (raw ν hS f hs)
          (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A) := by
  have hpair := from_strong htop (strong_pair hS A h.limit)
  have hlim := hv.inner h.limit.1 htop hpair
  refine ⟨_,half_pos hpos,?_⟩
  have hu : Tendsto (fun i => (u i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop
  filter_upwards [hlim.eventually_const_lt (half_lt_self hpos),
    (hu.eventually (eventually_gt_atTop (8*(s:ℝ)))).filter_mono htop] with i hi hui
  have hroom : 2*(s:ℝ) < width 1 (u i) := by rw [width,one_mul]; linarith only [hui]
  rw [pair_source hν hS hs h₈ (h.pos i) hroom hA] at hi
  have hD : 0 < DX ν (bounded ν hS f hs) (width 1 (u i)) := by
    refine (norm_nonneg _).lt_of_ne' ?_
    intro he
    change DX ν (bounded ν hS f hs) (width 1 (u i)) = 0 at he
    rw [he,inv_zero,zero_mul] at hi
    exact (not_lt_of_ge (half_pos hpos).le) hi
  rw [← div_eq_inv_mul] at hi
  exact ((lt_div_iff₀ hD).mp hi).le

theorem recovers_of_calibrated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Equator.Rigid.Measured ν S f)
    (h : Realizes ν S f u Q) (htop : (p : Filter ℕ) ≤ atTop)
    (hs : 0 < s) (h₈ : 8 ≤ s) {ρ ρ' : ℝ}
    (hρ : 11/4 < ρ) (hρ' : ρ < ρ') (h₃ : ρ' < 3)
    (hD : Tendsto (fun i => (width 1 (u i))^ρ * DX ν (bounded ν hS f hs) (width 1 (u i))) atTop atTop)
    {v : Magnetic Q} {g : Thermal.Dose.Leg.Geometry (Equator.Rigid.normalizedKernel Q)
      (Equator.Law.dimension f Q)}
    (hv : Unit.Calibrated g (Thermal.Dose.Recovery.candidate f Q) (integrableWords_of_limit h.limit) v)
    (hStrong : StrongOn hS f h.pos p (fun i => Thermal.Bond.Single.Barrier.Compact.Variable.source ν (u i) (bounded ν hS f hs)) v) :
    Thermal.Bond.Recovers ν hS f := by
  have hsc := (hw.primary hν hS hf h.cluster).2.1
  obtain ⟨A,hA,hOut,hPos⟩ := (hv.face hν hS hf hw h hsc).2.2.2.2
  obtain ⟨c,hc,hPair⟩ := signal hν hS h htop hs h₈ hStrong hOut hPos
  exact recovers_of_response hν hS hf hw h htop hs hA hOut hρ hρ' h₃ hD hc hPair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
