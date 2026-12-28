module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Displacement
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! Detect pointwise loss on any translated cube of fixed positive
physical size strictly inside the observation box. The size is chosen
before the lattice spacing tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Point)
open NonGaussian.Threshold (boxDensity)
open Stress (position)

variable {R : ℕ} {ν : Collision.State} {ρ ε U z β : ℝ} {x : Site} {X : Point 2}

theorem cube (hR : 0 < R) (hρ : 0 < ρ) (hX : ‖X‖ + 2*ρ ≤ 1)
    (hx : dist (position (reciprocal R hR) x) X ≤ ρ) :
    ∃ D : Finset Site, D ⊆ box R ∧ (ρ * R)^3 ≤ (D.card : ℝ) ∧
      ∀ y ∈ D, dist (position (reciprocal R hR) y) X ≤ 2*ρ := by
  let k := ⌊ρ * R⌋₊
  let a := reciprocal R hR
  let D := (box k).image fun z => z + x
  have hu : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hz (y : Site) : ‖position a y‖ = (R:ℝ)⁻¹ * ‖y‖ := norm_sample_site a y
  have hd (y) (hy : y ∈ D) : dist (position a y) X ≤ 2*ρ := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have he : position a (w+x) - position a x = position a w := by
      funext j
      simp [position,mul_add]
    refine (dist_triangle _ (position a x) _).trans ?_
    rw [dist_eq_norm,he,hz,two_mul]
    refine add_le_add ?_ hx
    rw [inv_mul_le_iff₀ hu,mul_comm]
    exact (mem_box_norm.mp hw).trans (Nat.floor_le (by positivity))
  refine ⟨D,fun y hy => mem_box_norm.mpr ?_,?_,hd⟩
  · have hb := norm_le_norm_sub_add (position a y) X
    rw [hz] at hb
    rw [← dist_eq_norm] at hb
    have hle : (R:ℝ)⁻¹ * ‖y‖ ≤ 1 := by linarith only [hb,hd y hy,hX]
    simpa only [inv_mul_le_iff₀ hu,mul_one] using hle
  unfold D
  rw [Finset.card_image_of_injective _ (add_left_injective x)]
  have hk : ρ * R ≤ ((k+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  exact (pow_le_pow_left₀ (by positivity) hk 3).trans
    (by exact_mod_cast succ_cube_le_card_box k)

theorem find (hν : IsFreeBoundaryState betaChi ν) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hR : 0 < R) (hρ : 0 < ρ) (hX : ‖X‖ + 2*ρ ≤ 1)
    (hx : dist (position (reciprocal R hR) x) X ≤ ρ)
    (hε : 0 < ε) (hU : 0 < U) (hc : z^2 * boxDensity ν R ≤ U)
    (hl : |(∫ σ, Dose.window ν R σ ∂(XY.freeState β).toMeasure) -
      (∫ σ, Dose.window ν R σ ∂ν.toMeasure)| ≤ ρ^3 * ε / U) :
    ∃ y : Site, dist (position (reciprocal R hR) y) X ≤ 2*ρ ∧
      z^2 * (twoPoint ν y - twoPoint (XY.freeState β) y) ≤ ε := by
  obtain ⟨D,hd,hs,he⟩ := cube hR hρ hX hx
  let F := fun y => z^2 * (twoPoint ν y - twoPoint (XY.freeState β) y)
  have hm (d : Site) : 0 ≤ F d := by
    unfold F
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (PhaseDiagram.Threshold.free_twoPoint_mono hβ.1.le hβ.2 d))
  have hp : 0 < (R:ℝ)^3 := pow_pos (Nat.cast_pos.mpr hR) _
  rw [boxDensity,← mul_div_assoc,div_le_iff₀ hp] at hc
  have hh : ∑ d ∈ D, F d ≤ (D.card:ℝ) * ε := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hd (fun d _ _ => hm d)).trans ?_
    unfold F
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (loss hν hβ hR hl) (sq_nonneg z)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ρ^3 * ε / U)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hU.ne']
    exact (le_of_eq (by ring : ρ^3 * ε * (R:ℝ)^3 = (ρ*R)^3 * ε)).trans
      (mul_le_mul_of_nonneg_right hs hε.le)
  have hD : 0 < (D.card:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hn : D.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hD)
  by_contra! h
  have hbad := Finset.sum_lt_sum_of_nonempty hn (fun y hy => h y (he y hy))
  rw [Finset.sum_const,nsmul_eq_mul] at hbad
  exact hbad.not_ge hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
