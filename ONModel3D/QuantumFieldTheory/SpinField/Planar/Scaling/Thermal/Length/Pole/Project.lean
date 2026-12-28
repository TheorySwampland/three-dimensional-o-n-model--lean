module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Motion

/-! Reflect about the plane halfway between the two normal coordinates.
Each reflected star is another box star at axial displacement 40s. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open MeasureTheory NonGaussian Dipole
open Ring.Lattice.Certificate
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState
  signedPermutation signedPermutation_isometry axisReflection coord_le_dist)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {i : Fin 3} {c d : Site}

private theorem axis_eq (hr : IsReflectionPositiveState ν.toMeasure) (t : ℝ)
    (i : Fin 3) (v : ℤ) (hv : v.natAbs = 40*s) :
    kernel ν s t 0 (Pi.single i v) = kernel ν s t 0 (center s) := by
  let e : Fin 3 → ℤ := fun _ => if v < 0 then -1 else 1
  let f := signedPermutation (Equiv.swap 0 i) e
  have he (j) : e j = 1 ∨ e j = -1 := by unfold e; split <;> simp
  have h0 : f 0 = 0 := by ext j; simp [f, signedPermutation]
  have hv' : f (center s) = Pi.single i v := by
    funext j
    change e j * center s (Equiv.swap 0 i j) = _
    by_cases hj : j = i
    · subst j
      rw [Equiv.swap_apply_right, center, Pi.single_eq_same, Pi.single_eq_same]
      unfold e
      split <;> simp only [neg_one_mul, one_mul] <;> omega
    · have hne : Equiv.swap 0 i j ≠ 0 :=
        fun h => hj ((Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm))
      rw [center, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, mul_zero]
  have h := kernel_map (signedPermutation_isometry (Equiv.swap 0 i) e he)
    (hr.cubic _ _ he) s t 0 (center s)
  rwa [show signedPermutation (Equiv.swap 0 i) e = f from rfl, h0, hv'] at h

private theorem echo_eq (hr : IsReflectionPositiveState ν.toMeasure) (t : ℝ)
    (k : ℤ) (hk : (k - 2*c i).natAbs = 40*s) :
    echo ν (Normal.axis i) k (field s t c) = kernel ν s t 0 (center s) := by
  let f := (Normal.axis i).mirror k
  have hf : reflect (Normal.axis i) k (field s t c) = field s t (f c) :=
    funext fun σ => (field_map s t c ((Normal.axis i).mirror_isometry k) σ).symm
  have he : f c = c + Pi.single i (k - 2*c i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [f, Normal.axis_mirror, axisReflection]
      ring
    · simp [f, Normal.axis_mirror, axisReflection, hj]
  rw [echo, hf, he]
  change kernel ν s t c _ = _
  simpa only [add_zero] using
    (kernel_shift hr s t c 0 (Pi.single i (k-2*c i))).trans (axis_eq hr t i _ hk)

theorem coord_cube {x : Site} (hx : x ∈ cube s c) (i : Fin 3) :
    |x i - c i| ≤ (s : ℤ) := by
  have h := (coord_le_dist x c i).trans (show dist x c ≤ (s:ℝ) by
    rw [dist_eq_norm]; exact mem_cube.mp hx)
  exact_mod_cast h

private theorem normal_le (hr : IsReflectionPositiveState ν.toMeasure) (t : ℝ)
    (hd : d i - c i = ((40*s : ℕ) : ℤ)) :
    kernel ν s t c d ≤ kernel ν s t 0 (center s) := by
  let k := c i + d i
  let n := Normal.axis i
  have hc : (↑(cube s c) : Set Site) ⊆ {x | n.ht x ≤ k} := by
    intro x hx
    change 2*x i ≤ c i + d i
    have := abs_le.mp (coord_cube hx i)
    omega
  have hd' : (↑(cube s d) : Set Site) ⊆ {x | k ≤ n.ht x} := by
    intro x hx
    change c i + d i ≤ 2*x i
    have := abs_le.mp (coord_cube hx i)
    omega
  have he : kernel ν s t c d ^ 2 ≤ echo ν n k (field s t c) * echo ν n k (field s t d) :=
    Reflection.complex_sq_le hr n (le_refl k) (cube s c).finite_toSet hc
      (cube s d).finite_toSet hd' (continuous_mark _ _ _) (mark_local (centre_mem _ _) t)
      (continuous_mark _ _ _) (mark_local (centre_mem _ _) t)
  have hp : 0 ≤ echo ν n k (field s t c) :=
    Reflection.complex_nonneg hr n (cube s c).finite_toSet (.inl hc)
      (continuous_mark _ _ _) (mark_local (centre_mem _ _) t)
  have he₁ := echo_eq (c := c) (i := i) (s := s) hr t k (by unfold k; omega)
  have he₂ := echo_eq (c := d) (i := i) (s := s) hr t k (by unfold k; omega)
  rw [he₁, he₂, ← sq] at he
  exact le_of_sq_le_sq he (hp.trans_eq he₁)

theorem project (hr : IsReflectionPositiveState ν.toMeasure) (t : ℝ)
    (hd : (d i - c i).natAbs = 40*s) :
    kernel ν s t c d ≤ kernel ν s t 0 (center s) := by
  rcases le_total (c i) (d i) with h | h
  · exact normal_le (i := i) hr t (by omega)
  · rw [kernel, realPair_comm]
    exact normal_le (c := d) (d := c) (i := i) hr t (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
