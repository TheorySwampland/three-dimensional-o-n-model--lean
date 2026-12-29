module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Cheap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Truncation

/-! Clip at a fixed height in units of the original wall
prediction. After this step the bounded test estimate needs no
uniform bound on the original amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

/-- The height bound is independent of the requested accuracy. -/
theorem clip (ht : Current.BoundedTwist) :
    ∃ M > (0:ℝ), ∀ δ > (0:ℝ), ∃ b ≥ 9, ∀ᶠ r : ℕ in atTop,
      ∀ F : Observable, IsBoundedObservable F → DependsOn F (box r : Set Site) →
      ∃ G : Observable, IsBoundedObservable G ∧ DependsOn G (box (b*r) : Set Site) ∧
        (∀ ω, |G ω| ≤ M * prediction F r) ∧
        prediction (F-G) (b*r) ≤ δ * prediction F r := by
  obtain ⟨D,_,hh⟩ := Stress.Fixed.Construction.smallHole_of_twist
    NonGaussian.Threshold.free_at_chi ht
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨A,hA,ha⟩ := cost_outer ht
  refine ⟨C*A,mul_pos hC hA,fun δ hd => ?_⟩
  have hu : Tendsto (fun b : ℕ => C*A*(D/b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop (a := D) tendsto_natCast_atTop_atTop).const_mul (C*A)
  obtain ⟨b,hb,ho,hi⟩ := ((eventually_ge_atTop 9).and (hh.and
    (hu.eventually_le_const hd))).exists
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_ge_atTop 2,ha,ho] with r hr ha' ho' F hf hs
  have hl : 8*r < b*r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨G,hg,hg',hp,he,_⟩ := Stress.Fixed.Construction.Trim.step (by omega) hl hC hA (hc r hr)
    (ha' _ (by omega)) ho' hf hs
  exact ⟨G,hg,hg',hp,he.trans (mul_le_mul_of_nonneg_right hi (prediction_nonneg ..))⟩

theorem bounded_decay (ht : Current.BoundedTwist) (he : 0 < ε) :
    ∃ k ≥ 1, ∀ r : ℕ, 0 < r → ∀ G : Observable, IsBoundedObservable G →
      DependsOn G (box r : Set Site) → ∀ M : ℝ, (∀ ω, |G ω| ≤ M) →
      ∃ c : ℝ, prediction (G - constant c) (k*r) ≤ ε*M := by
  obtain ⟨k,hk,d,_,hd,h⟩ := cheap ht (half_pos he)
  refine ⟨k*k,Nat.mul_pos (by omega) (by omega),fun r hr G hg hs M hm => ?_⟩
  have hl : r ≤ k*(k*r) := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨c,hc⟩ := (h r hr).prediction_le hr hl hg hs hm
  have hp : 0 ≤ M := (abs_nonneg _).trans (hm (Stress.Fixed.exterior 0))
  rw [mul_assoc]
  refine ⟨c,hc.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd]) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
