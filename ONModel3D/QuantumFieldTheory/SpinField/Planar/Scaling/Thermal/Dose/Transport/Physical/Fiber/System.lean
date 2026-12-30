module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.System
import Mathlib.Tactic.FieldSimp

/-! The physical fiber carries the terminal system of the shell argument as soon as the
priced lattice readings of the shells are measured. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

open Equator.Rigid.Special.Axis.Dilation (Dilates dilation)
open Equator.Rigid.Special.Axis.Purity (frame)
open Thermal.Exclusion.Delete.Exterior (System Shell.Flux.Measured)

/-- A size comparable to the first grid is comparable to the exponential scale. -/
theorem scale_ratio {l : Filter ℕ} {t : ℕ → ℝ} {M r : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) l (𝓝 1))
    (hr : Tendsto (fun i => (r i : ℝ) / M i) l (𝓝 b)) :
    Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) l (𝓝 b) := by
  have h₁ := hr.mul hM
  rw [mul_one] at h₁
  refine h₁.congr' ?_
  filter_upwards [hM.eventually_ne one_ne_zero] with i hi
  have h₂ : (M i : ℝ) ≠ 0 := fun h => hi (by rw [h, zero_div])
  rw [Real.exp_neg]
  field_simp

/-- A size with a positive exponential ratio is unbounded. -/
theorem scale_top {l : Filter ℕ} {t : ℕ → ℝ} (ht : Tendsto t l atTop) {r : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hr : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) l (𝓝 b)) : Tendsto r l atTop := by
  have h₁ := (Real.tendsto_exp_atTop.comp ht).atTop_mul_pos hb hr
  refine tendsto_natCast_atTop_iff.mp (h₁.congr fun i => ?_)
  rw [Function.comp_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ


/-- The terminal system of the physical fiber. -/
theorem physical_system (hB : Current.BoundedTwist) {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V)
    (h : Speed G T) (hd : Dilates G T (dilation h.future)) {m}
    (S : Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock))
    (q : Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m)
    (I : Submodule ℂ (Hilbert hν v₀ τ)) (hI : IsClosed (I : Set (Hilbert hν v₀ τ)))
    {M : ℕ → ℕ} (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1)) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ᶠ k in atTop, Shell.Flux.Measured (frame hν hW τ (realizes hν hu hW ht q I hI)) (motion S q I hI) M c k) :
    ∃ A > (0:ℝ), ∀ᶠ k in atTop,
      System (frame hν hW τ (realizes hν hu hW ht q I hI)) (motion S q I hI) M k A := by
  have hM' : Tendsto (fun i => Real.exp (-(t i)) * (M i : ℝ)) U (𝓝 1) :=
    hM.congr fun i => by rw [Real.exp_neg, div_eq_inv_mul]
  refine Thermal.Exclusion.Delete.Exterior.Shell.Flux.system hB (scale_top τ one_pos hM') (regular S q I hI)
    (frame_positive hν hu hW ht q I hI) (unit_step S q I hI)
    (physical_plates r hν hS ha hl hn hu hW ht he S₀ h hd S q I hI hM) hc hs ?_
  filter_upwards [eventually_ge_atTop 4] with k hk b hb r' hr
  have h₁ := scale_ratio hM hr
  exact Axis.Purity.frame_local hν hW τ _ hb (scale_top τ hb h₁) h₁ hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
