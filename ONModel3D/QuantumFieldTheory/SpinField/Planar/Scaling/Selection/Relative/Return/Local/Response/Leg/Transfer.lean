module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Grid
public import UniqueCFT.Analysis.Rigidity.Ward.Generator
public import UniqueCFT.Analysis.Rigidity.Ward.GeneratorOrder

/-! The one-block transfer of neutral columns and its logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open UniqueCFT.Rigidity.Ward (Flux flow generator twist logRadius)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label insertionCorrection insertionScale)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {n N : ℕ} (w : Letter.Period.Neutral s)

/-- One block of the neutral columns, for the jets of an arc. -/
def transfer (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) :
    (Fin r → Jet ℂ N) →L[ℝ] (Fin r → Jet ℂ N) :=
  LinearMap.toContinuousLinearMap ((Pair.arcStep a M w φ).restrictScalars ℝ)

/-- The logarithm of the transfer per unit of logarithmic scale. -/
def rate (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) :
    (Fin r → Jet ℂ N) →L[ℝ] (Fin r → Jet ℂ N) := generator (Real.log b) (N+1) (transfer a M w φ)

variable {a M}

private def stepMatrix (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N)
    (G : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) : Matrix (Fin r) (Fin r) (Jet ℂ N) :=
  Matrix.of fun i j => Pair.jetRead a M φ (a.eval M (G i j))

private theorem step_mul (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N)
    (G H : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) :
    stepMatrix φ (G*H) = stepMatrix φ G*stepMatrix φ H := by
  ext i j
  simp only [stepMatrix,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul]

private theorem step_one (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) :
    stepMatrix φ (1 : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) = 1 := by
  ext i j
  rw [stepMatrix,Matrix.of_apply,Matrix.one_apply,Matrix.one_apply]
  split
  · rw [map_one,map_one]
  · rw [map_zero,map_zero]

private theorem transfer_matrix (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) (c : Fin r → Jet ℂ N) :
    transfer a M w φ c = (stepMatrix φ (1+w.increment)).mulVec c := by
  have h : stepMatrix φ (1+w.increment) = 1+Pair.arcIncrement a M w φ := by
    ext i j
    have h₁ := congrFun (congrFun (step_one φ) i) j
    rw [stepMatrix,Matrix.of_apply] at h₁
    rw [stepMatrix,Matrix.of_apply,Matrix.add_apply,map_add,map_add,h₁,Matrix.add_apply]
    rfl
  rw [h,Matrix.add_mulVec,Matrix.one_mulVec]
  rfl

theorem transfer_nilpotent (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) :
    (transfer a M w φ-1)^(N+1) = 0 := by
  have h (k : ℕ) (c : Fin r → Jet ℂ N) :
      ((transfer a M w φ-1)^k) c = ((Pair.arcStep a M w φ-1)^k) c := by
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ (transfer a M w φ-1) k,pow_succ (Pair.arcStep a M w φ-1) k]
      exact ih _
  refine ContinuousLinearMap.ext fun c => ?_
  rw [h,Pair.arc_nilpotent]
  rfl

private theorem log_base (v : Model Q Δ m A) : Real.log b ≠ 0 :=
  (Real.log_pos (Smooth.base_one v)).ne'

theorem flow_rate (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) :
    flow (rate a M w φ) (Real.log b) = transfer a M w φ :=
  UniqueCFT.Rigidity.Ward.generator_step (log_base v) (transfer_nilpotent w φ)

theorem rate_nilpotent (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) : IsNilpotent (rate a M w φ) :=
  UniqueCFT.Rigidity.Ward.generator_nilpotent (transfer_nilpotent w φ)

variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

theorem transfer_project (c : Fin r → Jet ℂ (n+1)) :
    columnProject r n (transfer a M w ψ c) = transfer a M w (lower a M ψ) (columnProject r n c) := by
  rw [transfer_matrix,transfer_matrix]
  funext i
  change Jet.project n (∑ j, _*c j) = ∑ j, _*Jet.project n (c j)
  rw [map_sum]
  exact sum_congr rfl fun j _ => map_mul _ _ _

theorem rate_project (c : Fin r → Jet ℂ (n+1)) :
    columnProject r n (rate a M w ψ c) = rate a M w (lower a M ψ) (columnProject r n c) := by
  have h₁ : (transfer a M w (lower a M ψ)-1)^(n+1+1) = 0 := by
    rw [pow_succ (transfer a M w (lower a M ψ)-1) (n+1),transfer_nilpotent,zero_mul]
  rw [rate,rate,UniqueCFT.Rigidity.Ward.generator_order _ (transfer_nilpotent w (lower a M ψ)) h₁]
  exact UniqueCFT.Rigidity.Ward.generator_intertwine _ _ (transfer_project w ψ) c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
