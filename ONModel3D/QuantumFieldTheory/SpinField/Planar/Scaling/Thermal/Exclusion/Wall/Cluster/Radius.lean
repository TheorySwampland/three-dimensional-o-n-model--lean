module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Geometry

/-! Choose the grouping parameter once for this ring. The diameter
bound retained by the packing argument keeps every prediction box away
from the near source, even when the number of labels tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open Filter Finset StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Cumulant (Near Packed fiber leftover mem_leftover mem_residual mem_fiber)
open Thermal.Dose.Prediction (Cell pivot radius scales size radius_le)
open Wall.Prediction (front front_bound)
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {B K n J : ℕ} {A η : ℝ}
  {p : Pair} {x : I → LatticeBond} {r : I → ℝ} {g : I → I} {S : Finset I}

/-- The choices are independent of the cardinality of the word. -/
theorem choose (hB : 8 < B) (hK : 256 ≤ K) (A : ℝ) (J : ℕ) :
    ∃ η > (0 : ℝ), (A+2)^(2*J) * η < 1 ∧ η ≤ Ring.width B K ∧
      A * (A+2)^J * η ≤ Ring.width B K := by
  have hw := Ring.width_pos hB hK
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht (d : ℝ) : Tendsto (fun t : ℝ => d * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hi.const_mul d
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and (((ht _).eventually_lt_const zero_lt_one).and
    ((hi.eventually_le_const hw).and ((ht _).eventually_le_const hw)))).exists

private theorem limit (hA : 1 ≤ A) (hη : 0 < η)
    (h₁ : η ≤ Ring.width B K) (h₂ : A * (A+2)^J * η ≤ Ring.width B K)
    (hr : Near n J x r) (hs : Thermal.Dose.Cumulant.Separated J A η x r g)
    (hd : ∀ l, Packed A η x r (fiber g l)) (U : Cell g S) :
    size A η x r U.val ≤ Ring.width B K * n := by
  have hw := hη.trans_le h₁
  obtain ⟨_, l, hl⟩ := mem_leftover.mp U.property
  have hu (i) (hi : i ∈ U.val) : i ∈ fiber g l :=
    mem_fiber.mpr (mem_residual.mp (hl.symm ▸ hi)).2
  refine max'_le (scales A η x r U.val) _ _ fun d h => ?_
  rcases mem_insert.mp h with rfl | h
  · positivity
  rcases mem_union.mp h with h | h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mul_le_mul h₁ (hr.2 i).1 (hr.1 i).1.le hw.le
  obtain ⟨⟨i,j⟩, hm, rfl⟩ := mem_image.mp h
  change (i, j) ∈ U.val ×ˢ U.val at hm
  rw [Finset.mem_product] at hm
  have ht := hd l n (fun t _ => (hr.2 t).1) i (hu i hm.1) j (hu j hm.2)
  refine (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hA)).trans ?_
  simp only [← mul_assoc]
  have hm := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ A+2) (hs.1 l)) (zero_le_one.trans hA)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hm hη.le).trans h₂) (Nat.cast_nonneg _)

theorem clearance (h : Geometry p B K n) (hx : ∀ i, x i ∈ bonds B K n)
    (hA : 1 ≤ A) (hη : 0 < η) (h₁ : η ≤ Ring.width B K)
    (h₂ : A * (A+2)^J * η ≤ Ring.width B K)
    (hr : Near n J x r) (hs : Thermal.Dose.Cumulant.Separated J A η x r g)
    (hd : ∀ l, Packed A η x r (fiber g l)) (U : Cell g S) :
    4 * (front B K n : ℝ) + 4 * radius A η x r U.val + 2 < ‖(x (pivot U)).1‖ := by
  have hm := (radius_le ..).trans (limit hA hη h₁ h₂ hr hs hd U)
  have hu : Ring.width B K * n < (Ring.radius B K n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb := (Ring.Lattice.mem_band.mp (XY.Current.mem_internal.mp (hx (pivot U))).1).1
  have hf : (10 : ℝ) ≤ Ring.radius B K n := by exact_mod_cast Delete.radius_lower h.collar h.fits
  linarith only [hm, hu, hb, hf, front_bound h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
