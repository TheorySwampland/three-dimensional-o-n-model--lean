module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail.Glue

/-!
# Removing the negative Fourier tail

Shift by the first retained index. The discarded coefficients define
a holomorphic function above the real axis. Subtract it there and
glue the result to the retained series below the axis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail

open Complex MeasureTheory Filter Metric Set
open scoped Topology ComplexOrder ENNReal

variable {a : ℤ → ℂ} {f : ℂ → ℂ} {j : ℤ} {U : Set ℂ} {b : ℝ}

def ahead (a : ℤ → ℂ) (j : ℤ) (n : ℕ) := a (n + j)
def behind (a : ℤ → ℂ) (j : ℤ) (n : ℕ) := a (-(n + 1) + j)

theorem summable_ahead (ha : Summable a) (j : ℤ) : Summable (ahead a j) :=
  ha.comp_injective (i := fun n : ℕ => (n:ℤ) + j) (by
    intro n m he
    change (n:ℤ) + j = m + j at he
    omega)

theorem summable_behind (ha : Summable a) (j : ℤ) : Summable (behind a j) :=
  ha.comp_injective (i := fun n : ℕ => -((n:ℤ)+1) + j) (by
    intro n m he
    change -((n:ℤ)+1) + j = -(m+1) + j at he
    omega)

private theorem wave_hasSum {c : ℕ → ℂ} (hc : Summable c) {z : ℂ} (hz : z.im = 0) :
    HasSum (fun n => c n * exp (-(n:ℂ) * z * I)) (wave c z) := by
  refine (Summable.of_norm_bounded hc.norm ?_).hasSum
  intro n
  rw [norm_term, hz, mul_zero, Real.exp_zero, mul_one]

theorem separate (ha : Summable a) (j : ℤ) (q : ℝ) :
    exp ((j:ℂ) * q * I) * (∑' n : ℤ, a n * exp (-(n:ℂ) * q * I)) =
      wave (ahead a j) q + exp (q * I) * wave (behind a j) (-q) := by
  let g := fun n : ℤ => a (n+j) * exp (-(n:ℂ) * q * I)
  have hpos : HasSum (fun n : ℕ => g n) (wave (ahead a j) q) := by
    refine (wave_hasSum (summable_ahead ha j) (ofReal_im q)).congr_fun fun n => ?_
    simp only [g, ahead, Int.cast_natCast]
  have hneg : HasSum (fun n : ℕ => g (-(n+1)))
      (exp (q * I) * wave (behind a j) (-q)) := by
    refine ((wave_hasSum (summable_behind ha j) (show (-(q:ℂ)).im = 0 by simp)).mul_left
      (exp (q * I))).congr_fun fun n => ?_
    simp only [g, behind, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [mul_left_comm (exp _), ← exp_add]
    congr 2
    ring
  refine Eq.trans ?_ (HasSum.of_nat_of_neg_add_one hpos hneg).tsum_eq
  rw [← (Equiv.addRight j).tsum_eq (fun n : ℤ => a n * exp (-(n:ℂ) * q * I)),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  change exp _ * (a (n+j) * exp (-((n+j:ℤ):ℂ) * q * I)) = g n
  rw [mul_left_comm (exp _), ← exp_add, Int.cast_add]
  unfold g
  congr 2
  ring

theorem extend_ahead (ha : Summable a) (j : ℤ) (hb : 0 < b) (hu : IsOpen U)
    (hs : ∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (he : ∀ᶠ q : ℝ in 𝓝 0, f q = ∑' n : ℤ, a n * exp (-(n:ℂ) * q * I)) :
    ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧
      (∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ V) ∧ DifferentiableOn ℂ H V ∧
      ∀ᶠ t : ℝ in 𝓝 0, H t = wave (ahead a j) t := by
  have hp : Summable (tilt (ahead a j) 0) := by simpa using summable_ahead ha j
  have hm : Summable (tilt (behind a j) 0) := by simpa using summable_behind ha j
  let F := fun z : ℂ => exp ((j:ℂ) * z * I) * f z - exp (z * I) * wave (behind a j) (-z)
  refine glue (F := F) hb hu hs ?_ (wave_diff hp) ?_ (wave_continuous hp) ?_
  · refine DifferentiableOn.sub (DifferentiableOn.mul (by fun_prop)
      (hf.mono inter_subset_left)) (DifferentiableOn.mul (by fun_prop)
        ((wave_diff hm).fun_comp (f := fun z => -z) (by fun_prop) ?_))
    intro z hz
    change (-z).im < 0
    simpa using (show 0 < z.im from hz.2)
  · refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop)
      (hf.continuousOn.mono inter_subset_left)) (ContinuousOn.mul (by fun_prop)
        ((wave_continuous hm).comp' (f := fun z => -z) (by fun_prop) ?_))
    intro z hz
    change (-z).im ≤ 0
    simpa using (show 0 ≤ z.im from hz.2)
  filter_upwards [he] with q hq
  unfold F
  rw [hq, separate ha, add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail
end
