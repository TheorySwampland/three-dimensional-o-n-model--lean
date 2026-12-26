module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Linear

/-! Each separated pair has a unique collision reading on the fixed
sample. Rigid motions reduce it to a function of distance, without
any assumption on its variation under dilation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision Filter NonGaussian.Harmonic QFTInfra.Foundation
open Return (Tail)
open Collision.Split (bump bump_concentrates)
open Collision.Pole (tip tip_ne_zero)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}

theorem reading_comm (μ : FieldLaw 2) (k : ℕ) (x y : Point 2) :
    reading μ k x y = reading μ k y x := by
  unfold reading
  exact congrArg (limUnder atTop) (funext fun n => repeated_comm μ k (bump x n) (bump y n))

theorem Sample.repeat_reading (h : Sample ν S z μ Δ U) (k : ℕ) {x y : Point 2} (hx : x ≠ y) :
    RepeatLimit μ k x y (reading μ k x y) := by
  obtain ⟨b,hb⟩ := h.unique k x y hx
  have he : reading μ k x y = b :=
    (hb _ _ (bump_concentrates x) (bump_concentrates y)).limUnder_eq
  rwa [he]

theorem Sample.mixed_reading (h : Sample ν S z μ Δ U) (k : ℕ) {x y : Point 2} (hx : x ≠ y) :
    MixedLimit μ k x y (reading μ k x y) :=
  h.mixed (h.repeat_reading k hx)

theorem Sample.radial (h : Sample ν S z μ Δ U) (k : ℕ) {x y : Point 2} (hx : x ≠ y) :
    reading μ k x y = reading μ k 0 (radius (x-y) • tip) := by
  obtain ⟨Q,hQ,ha⟩ := Magnetic.axis (x-y)
  have he : Q.mulVec (x-y) = radius (x-y) • tip := by
    rw [ha,← radius_eq_length]
    funext i
    by_cases hi : i = 0 <;> simp [Pair.axisPoint,Pole.tip_coord,hi]
  rw [reading_comm μ k 0]
  refine h.rigid hQ (h.repeat_reading k hx) ?_
  rw [he]
  exact h.repeat_reading k (smul_ne_zero (radius_pos (sub_ne_zero.mpr hx)).ne' tip_ne_zero)

private theorem unit_limit (h : Sample ν S z μ Δ U) (k : ℕ) :
    Tendsto (fun j => repeated μ k (bump 0 j) (bump tip j)) atTop (𝓝 (unitReading μ k)) :=
  h.repeat_reading k tip_ne_zero.symm _ _ (bump_concentrates _) (bump_concentrates _)

theorem Sample.unit_zero (h : Sample ν S z μ Δ U) : unitReading μ 0 = 1 :=
  tendsto_nhds_unique (unit_limit h 0) (by simp [repeated,moment])

theorem Sample.unit_one (h : Sample ν S z μ Δ U) : unitReading μ 1 = 1 := by
  have ht := pair_tendsto_of_concentrates h.unit tip_ne_zero.symm
    (bump_concentrates _) (bump_concentrates _)
  have he := tendsto_nhds_unique (unit_limit h 1) ((Complex.continuous_re.tendsto _).comp ht)
  rwa [Complex.ofReal_re,(Pole.unit_tip Δ).2] at he

theorem Sample.unit_nonneg (h : Sample ν S z μ Δ U) (k : ℕ) : 0 ≤ unitReading μ k :=
  ge_of_tendsto' (unit_limit h k) fun j =>
    h.repeated_nonneg ((bump_concentrates _).window j) ((bump_concentrates _).window j) k

theorem Sample.unit_step (h : Sample ν S z μ Δ U) (k : ℕ) :
    unitReading μ (k+1) ≤ ((k : ℝ)+1) * unitReading μ k := by
  have he := le_of_tendsto_of_tendsto' (unit_limit h (k+1))
    (((unit_limit h 1).mul (unit_limit h k)).const_mul ((k+1 : ℕ) : ℝ)) fun j =>
      h.replicate_bound ((bump_concentrates _).window j) ((bump_concentrates _).window j) k
  rwa [h.unit_one,one_mul,Nat.cast_succ] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
