module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Observation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Block
import Mathlib.Tactic.Linarith

/-! A unit interval suffices for both passages between physical
and integer logarithmic times. To visit the preceding integer, first
move the signal back by one and then use the forward comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Peak.Wall (Table Template terminal)
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (error)
open MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α κ ξ t₀ K : ℝ}
    {V : ℝ → Raw} {T : Template (signal V)} {t : ℕ → ℝ}

private theorem unit_interval {ι : Type*} [Preorder ι] {x y : ι → ℝ}
    (h : Table V T α κ ξ t₀ K) (hy : Tendsto y atTop atTop)
    (hz : Tendsto (signal V ∘ x) atTop (𝓝 0))
    (hw : ∀ᶠ i in atTop, x i ≤ y i ∧ y i - x i ≤ 1) :
    Tendsto (signal V ∘ y) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := Quiet.block h 1
  have he : Tendsto (error (ξ/2) ∘ y) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (half_pos h.power)).comp hy)
  have hu := (hz.add he).const_mul C
  rw [add_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => signal_nonneg ..) ?_
  filter_upwards [hy.eventually hb,hw] with i hi hxy
  exact hi _ hxy.1 hxy.2

theorem grid_zero (h : Table V T α κ ξ t₀ K)
    (hz : Tendsto (fun n : ℕ => signal V n) atTop (𝓝 0)) :
    Tendsto (signal V) atTop (𝓝 0) := by
  refine unit_interval (x := fun s : ℝ => (⌊s⌋₊ : ℝ)) h tendsto_id
    (hz.comp tendsto_nat_floor_atTop) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  exact ⟨Nat.floor_le hs,sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one s).le⟩

theorem grid_visit (ht : Tendsto t atTop atTop) (hν : IsFreeBoundaryState betaChi ν)
    (h : Table V T α κ ξ t₀ K) (hz : Tendsto (signal V ∘ t) atTop (𝓝 0)) :
    Tendsto (fun i => signal V (⌊t i⌋₊ : ℝ)) atTop (𝓝 0) := by
  refine unit_interval (x := fun i => t i + (-1)) (y := fun i => (⌊t i⌋₊ : ℝ)) h
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp ht))
    (shifts hν h ht hz (-1)) ?_
  filter_upwards [ht.eventually_ge_atTop 0] with i hi
  constructor <;> linarith only [Nat.floor_le hi,Nat.lt_floor_add_one (t i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
