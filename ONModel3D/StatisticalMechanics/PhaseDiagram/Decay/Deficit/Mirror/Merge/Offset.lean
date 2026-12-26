module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Region

/-! Assigning distinct group codes to translation distances along the single transverse ray.
The shifts depend only on the group and a bound on the diameter of all positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

variable {L : ι → List (Finset ι)} {R : ℝ} {T : ℕ} {χ : ι → ℤ}

/-- Translate each group by a different multiple of one common, large vector. -/
def offset (R : ℝ) (T : ℕ) (χ : ι → ℤ) (i : ι) : Site :=
  (((⌈R⌉₊ : ℤ) + 2*T) * χ i) • ray

omit [DecidableEq ι] in
theorem offset_separation (n : Normal) (hn : IsFace n) {i j : ι} (hc : χ i ≠ χ j) :
    (⌈R⌉₊ : ℤ) + 2*T ≤ |n.ht (offset R T χ i) - n.ht (offset R T χ j)| := by
  rw [offset, offset, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul,
    ← sub_mul, ← mul_sub, mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (⌈R⌉₊:ℤ) + 2 * T)]
  exact le_mul_of_one_le_right (by positivity)
    (Int.one_le_abs (mul_ne_zero (sub_ne_zero.2 hc) (ray_ne hn)))

omit [DecidableEq ι] in
theorem offset_spec (hc : ∀ i j, shares L i j ↔ χ i = χ j)
    (hx : ∀ i j, x i ∈ ball (x j) T) (R : ℝ) :
    Offset R x (x + offset R T χ) L := by
  refine ⟨fun i j h => ?_,fun i j h n hn => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, offset, offset, (hc i j).1 h, add_sub_add_right_eq_sub]
  · have h₁ := offset_separation (R := R) (T := T) n hn (mt (hc i j).2 h)
    have h₂ := ht_ball n (hx i j)
    have h₃ : (⌈R⌉₊:ℤ) ≤ |n.ht ((x + offset R T χ) i) - n.ht ((x + offset R T χ) j)| := by
      rw [Pi.add_apply, Pi.add_apply, map_add, map_add, le_abs]
      rw [le_abs] at h₁
      omega
    exact (Nat.le_ceil R).trans (by exact_mod_cast h₃)

omit [DecidableEq ι] in
theorem offset_near {i j : ι} (hc : χ i = χ j) (R : ℝ) (T : ℕ) :
    (x + offset R T χ) i - (x + offset R T χ) j = x i - x j := by
  rw [Pi.add_apply, Pi.add_apply, offset, offset, hc, add_sub_add_right_eq_sub]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
