module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Origin

/-! An outer dipole at any fixed dyadic radius reads the original
vacuum-centered inner seed through the true exterior prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical Critical.Interaction QFTInfra.Foundation Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Bond (State Observable dipole)
open Thermal.Bond.Single (Pulse vector predicted action)
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.History.Moment (DX)
open Thermal.Infrared (Dipole)
open Thermal.Infrared.Correlation (one)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {s : ℕ} {Δ : ℝ}

def responseWindow (ν : State) (hS : IsRawField S) (f : RealTest)
    (Δ : ℝ) (hs : 0 < s) (j : ℕ) : Observable :=
  ((2:ℝ)^j)^(2*Δ) • Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal s hs)
    (Thermal.Infrared.Correlation.outer.scale (2^j))

private theorem response_depends (hS : IsRawField S) (hs : 0 < s) (j : ℕ)
    (A : Set Site) (hA : ∀ x ∈ A, ‖x‖ ≤ (2:ℝ)^j*s) :
    DependsOn (responseWindow ν hS f Δ hs j) Aᶜ := by
  intro σ τ he
  rw [responseWindow,ContinuousMap.smul_apply,ContinuousMap.smul_apply]
  congr 1
  apply Thermal.Infrared.sample_congr
  intro x hx
  have hy : x ∈ A := by
    by_contra h
    exact hx (he x h)
  have hp : 0 < (2:ℝ)^j := by positivity
  have hsmall : ‖((2:ℝ)^j)⁻¹ • latticePoint (reciprocal s hs).val x‖ ≤ 1 := by
    rw [Thermal.Infrared.scaled_norm hs hp,inv_mul_le_iff₀ (by positivity),mul_one,mul_comm]
    exact hA x hy
  obtain ⟨h₁,h₂⟩ := seed_windows.far _ (hsmall.trans (by norm_num))
  exact ⟨by simp [Dipole.scale,Thermal.Infrared.resize_apply _ hp,h₁],
    by simp [Dipole.scale,Thermal.Infrared.resize_apply _ hp,h₂]⟩

theorem response_pair_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : 0 < s) (h₈ : 8 ≤ s) (j : ℕ) :
    ⟪predicted ν ((2:ℝ)^j*s) (bounded ν hS f hs),vector ν (responseWindow ν hS f Δ hs j)⟫_ℝ =
      one (law ν S (probeUnit ν S f) (reciprocal s hs)) Δ Thermal.Infrared.Correlation.outer seed j := by
  have h₁ : DependsOn (responseWindow ν hS f Δ hs j) (Thermal.Bond.ball ((2:ℝ)^j*s) : Set Site)ᶜ := by
    apply response_depends hS hs
    intro x hx
    refine le_trans ?_ (Thermal.Bond.mem_ball.mp hx).le
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (NonGaussian.Height.point x))).mpr
    intro k
    rw [Int.norm_eq_abs]
    exact NonGaussian.Height.Wave.abs_coord_le (NonGaussian.Height.point x) k
  have h₂ : DependsOn (responseWindow ν hS f Δ hs j) (box s : Set Site)ᶜ := by
    apply response_depends hS hs
    intro x hx
    exact (mem_box_norm.mp hx).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  rw [Wall.Read.Word.Variable.predicted_pair hν h₁,real_inner_comm,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial]
  rw [pair_eq hν hS f hs h₈ _ h₂]
  simp only [responseWindow,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ (_ ^ (2*Δ)),
    integral_const_mul,raw,Thermal.Infrared.sample_pair,one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
