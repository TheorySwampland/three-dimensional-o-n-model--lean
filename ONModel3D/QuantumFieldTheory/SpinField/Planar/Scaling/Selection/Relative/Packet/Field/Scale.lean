module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Preparation
import Mathlib.Tactic.FieldSimp

/-! Keep the exact magnetic unit at the terminal scale of each
finite restart. One application of the field dilation recovers the
preceding unit. At fixed depth all accumulated factors tend to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Critical MeasureTheory Filter QFTInfra.Foundation NonGaussian
open Meet.Restart (boxUnit box_factor)
open Stress
open Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}

def factor (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (m : ℕ) :
    ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, L => factor ν Δ m n L *
      Stair.multiplier ν m ((combine m)^[n] L) ((width m:ℝ)^Δ)

def adjusted (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ : ℝ) (m n L : ℕ) (σ : SpinConfiguration 2) : Field 2 :=
  factor ν Δ m n L • Sphere.sample ν S ((combine m)^[n] L) σ

theorem reduce (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (Δ : ℝ) (m n L : ℕ) (σ : SpinConfiguration 2) :
    Sensor.D Δ m (adjusted ν S Δ m (n+1) L σ) = adjusted ν S Δ m n L σ := by
  let N := (combine m)^[n] L
  have ha := Recovery.Letter.Bump.scale_pos hν (combine m N)
  have hb := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (width_pos m) : 0 < (width m:ℝ)) Δ
  apply ContinuousLinearMap.ext
  intro f
  rw [adjusted,Function.iterate_succ_apply',factor,adjusted]
  change ((width m:ℝ)^3 / (width m:ℝ)^Δ) *
    ((factor ν Δ m n L * Stair.multiplier ν m N ((width m:ℝ)^Δ)) *
      (Recovery.Letter.Bump.scale ν (combine m N) * S (Recovery.Letter.Bump.mesh (combine m N)) σ
        (Dilation.pull (Recovery.Letter.Restart.wide m) f))) =
      factor ν Δ m n L * (Recovery.Letter.Bump.scale ν N * S (Recovery.Letter.Bump.mesh N) σ f)
  rw [Stair.multiplier,← Recovery.Letter.Restart.mesh m N,Dilation.raw hS]
  change _ = factor ν Δ m n L * (Recovery.Letter.Bump.scale ν N * ((width m:ℝ)^3 * _))
  field_simp

theorem factor_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (Meet.Restart.joint hν S p μ c).NeBot) (m n : ℕ) :
    Tendsto (factor ν Δ m n) (Meet.Restart.joint hν S p μ c) (𝓝 1) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    have ht := ih.mul (Meet.Restart.Tagged.visits hν hS hp hμ hΔ hc m n).2
    rw [one_mul] at ht
    exact ht

theorem field_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (Meet.Restart.joint hν S p μ c).NeBot) (m n : ℕ) :
    Tendsto (fun L => ν.map (Sphere.sample ν S ((combine m)^[n] L)))
      (Meet.Restart.joint hν S p μ c) (𝓝 (μ.map (fun ω => c.val • ω))) := by
  have ht := (Meet.Restart.Tagged.visits hν hS hp hμ hΔ hc m n).1.1
  simp only [law,box_factor] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
