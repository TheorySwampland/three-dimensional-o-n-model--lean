module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Local
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Positivity

/-! The time-zero phase on an original open window uses only the slab multipliers of the given grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Light.Plane (nested_le rectangle localNet localNet_mono)
open Rigid.Special.Axis.Trace (actual_grid)
open Rigid.Special.Axis.Transfer (planeComplex)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "htU" => ht.mono_left hu
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem actual (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {M : MomentFamily 2} (hm : RepresentsMoments Q M) {c Δ : ℝ}
    (hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ) :
    Data P₀ j₀ hm c Δ := by
  have hj := j_vacuum r hν hS ha hl hn hu (nested_le U hv) ht he
  refine ⟨hunit,fun _ => exists_ray hν hS hp hQ hm c,hj,?_⟩
  intro D ho hb d e hd ψ x b hs
  obtain ⟨X,hX,hx⟩ := b
  apply Screen.of_multiplier (by rw [hj]; exact separates P₀ hb)
  intro s
  have hh (f : ℝ → ℝ) (hf : Continuous f) (h₁ : ∀ y x, |f y - f x| ≤ |y-x|)
      (h₂ : ∀ y, |f y| ≤ 1) :
      Multiplier (planeNet (P₀).net D) j₀ 1 (fun w => f (s*x w)) := by
    let g := fun z => f (s * (c*z))
    have hg : Continuous g := hf.comp (continuous_const.mul (continuous_const.mul continuous_id))
    have hi (y x : ℝ) : |g y - g x| ≤ (|s*c|+1) * |y-x| := by
      refine (h₁ _ _).trans ?_
      rw [← mul_assoc,← mul_assoc,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    have hgrid := actual_grid hν hS ha hl hn hu hv ht he
    rw [show planeNet (P₀).net D = localNet hν (nested_le U hv) htU D from hgrid.plane ho]
    have h := slab_multiplier r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hX hs hg
      (show 0 < |s*c|+1 by positivity) one_pos hi (fun _ => h₂ _)
    refine (h.mono (localNet_mono _ _ _ hd) le_rfl).congr ?_
    filter_upwards [hx] with w hw
    rw [hw]
    rfl
  exact ⟨hh Real.cos Real.continuous_cos Real.abs_cos_sub_cos_le Real.abs_cos_le_one,
    hh Real.sin Real.continuous_sin Real.abs_sin_sub_sin_le Real.abs_sin_le_one⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
