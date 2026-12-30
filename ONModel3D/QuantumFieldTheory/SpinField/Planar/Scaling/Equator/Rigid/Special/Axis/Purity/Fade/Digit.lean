module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Mirror
import Mathlib.Tactic.Linarith

/-! Digit matrices between two transfer powers act by their real readings
when their entries are nonnegative. The vacuum matrix element is the mean of
the same reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Recovery.Plane.Sheet.Mirror
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction (freeCube prediction_le_integral freeCube_interior)
open Stress.Fixed.Gap.Free.Reading.Cluster (bounded_centered centered_support gain)
open Equator.Rigid.Special.Axis.Purity.Insert (sandwich sandwich_sub sandwich_smul sandwich_congr step_pow step_adjoint Plays)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {s : Finset Bit} (M : Matrix (Row s) (Row s) ℂ)

local notation "Ω" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure

/-- Vacuum pairing of a digit matrix. -/
theorem digit_mean (hm : ∀ x y, 0 ≤ M x y) :
    ⟪Ω, Edge.digit hν s M Ω⟫_ℂ = ((∫ σ, reading M σ ∂ν.toMeasure : ℝ) : ℂ) := by
  have hb : Time.Bounded (fun _ : Config => (1 : ℂ)) := ⟨1,fun _ => (norm_one).le⟩
  have h := (Assembly.ordinary hν M).inserts (fun _ => 1) (fun _ => 1)
    measurable_const measurable_const hb hb
  rw [Time.project_one,Time.project_one] at h
  rw [MatrixAction.digit_eq_action,← h,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [star_one,one_mul,mul_one,reading_kernel M hm]
  rfl

private theorem sandwich_one (a b : ℕ) (h : IsBoundedObservable (fun _ => (1:ℝ))) :
    sandwich hν h a b = forward hν ^ (a+b) := by
  have hp := Plays.sandwich hν h (s := 0) (fun _ _ _ => rfl) (Nat.zero_le a) (Nat.zero_le b)
  exact hp.unique ((Plays.forward hν (a+b)).congr (by simp))

private theorem constant_sandwich (a b : ℕ) (z : ℝ) (hz : IsBoundedObservable (fun _ => z)) :
    sandwich hν hz a b = (z:ℂ) • forward hν ^ (a+b) := by
  have h : IsBoundedObservable (fun _ => (1:ℝ)) := .of_continuous continuous_const
  have he : (fun _ : Config => z) = z • (fun _ => (1:ℝ)) :=
    funext fun _ => (mul_one z).symm
  rw [sandwich_congr hν hz (h.smul z) a b he,sandwich_smul hν h,sandwich_one hν a b h]

/-- An insertion as a digit matrix, with at least one time step on each side. -/
theorem digit_sandwich (hm : ∀ x y, 0 ≤ M x y) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sandwich hν (reading_bounded M) a b = forward hν ^ a * (Edge.digit hν s M * forward hν ^ b) := by
  have hsup : DependsOn (reading M) {u : Site | |u 0| ≤ ((1:ℕ):ℤ)} :=
    (reading_support M).mono fun _ hx => Support.time_le_one hx
  have h₁ := Plays.sandwich hν (reading_bounded M) hsup ha hb
  rw [MatrixAction.digit_eq_action]
  have h₂ := (Plays.forward hν a).mul ((Plays.forward hν b).block (Assembly.ordinary hν M)
    hb measurable_const)
  refine h₁.unique (h₂.congr (funext fun σ => ?_))
  rw [one_mul,mul_one,reading_kernel M hm]
  rfl

/-- The difference of the two pairings is a single centered sandwich. -/
theorem digit_center (hm : ∀ x y, 0 ≤ M x y) {n : ℕ} (hn : 1 ≤ n) (x : Whole ν) :
    let y := (step hν ^ n) x
    ⟪y, Edge.digit hν s M y⟫_ℂ - ⟪Ω, Edge.digit hν s M Ω⟫_ℂ * ⟪y,y⟫_ℂ =
      ⟪x,sandwich hν (bounded_centered ν (reading_bounded M)) (2*n) (2*n) x⟫_ℂ := by
  let z := ∫ σ, reading M σ ∂ν.toMeasure
  have hz : IsBoundedObservable (fun _ => z) := .of_continuous continuous_const
  have he : Stress.Fixed.Construction.Mesh.Grid.centered ν (reading M) = reading M - (fun _ => z) := rfl
  dsimp only
  rw [sandwich_congr hν (bounded_centered ν (reading_bounded M)) ((reading_bounded M).sub hz) _ _ he,
    sandwich_sub hν (reading_bounded M) hz,constant_sandwich hν _ _ z hz,
    digit_sandwich hν M hm (a := 2*n) (b := 2*n) (by omega) (by omega),pow_add,← step_pow,
    sub_apply,smul_apply,inner_sub_right,inner_smul_right,digit_mean hν M hm]
  have hs (w : Whole ν) : ⟪(step hν ^ n) x, w⟫_ℂ = ⟪x,(step hν ^ n) w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,step_adjoint]
  rw [hs,hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
