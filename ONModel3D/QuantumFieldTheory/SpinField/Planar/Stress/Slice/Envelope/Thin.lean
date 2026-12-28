module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Square

import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! # Uniform estimates for removing a magnetic collision region -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open OrderedPhase.Wick (abs_integral_mul_le_sqrt)
open Filter
open scoped Topology

variable {n : ℕ} {p : ℝ} {K : Set (Config 2 (n+1))}

/-- A test can depend on all coordinates and on the displacement.
Its squared mass, taken before applying the singular kernel, controls
the corresponding deleted contribution. -/
theorem twoVertex_test_bound (hp : 0 < p) (hp' : p < 3/2) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Point 2) (E : Set (Config 2 (n+1))), E ⊆ K →
      ∀ w : Config 2 (n+1) → ℝ, IntegrableOn (fun z => w z ^ 2) E →
        |∫ z in E, w z * ∏ i, twoVertex p v (z 0) (Fin.tail z) i| ≤
          C * Real.sqrt (∫ z in E, w z ^ 2) := by
  obtain ⟨C, hC, hb⟩ := twoVertex_sq_bound hp hp' hK
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun v E hE w hw => ?_⟩
  have hi := (hb v).1
  have hu := (integral_mono_measure (Measure.restrict_mono hE le_rfl)
    (ae_of_all _ fun _ => sq_nonneg _) hi).trans (hb v).2
  rw [mul_comm (Real.sqrt C)]
  exact (abs_integral_mul_le_sqrt (f := w) (g := TwoPointRow.product p v)
    hw (hi.mono_set hE)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _))

/-- Unweighted control by the square root of the deleted volume. -/
theorem twoVertex_set_bound (hp : 0 < p) (hp' : p < 3/2) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Point 2) (E : Set (Config 2 (n+1))), E ⊆ K →
      |∫ z in E, ∏ i, twoVertex p v (z 0) (Fin.tail z) i| ≤
        C * Real.sqrt (volume.real E) := by
  obtain ⟨C, hC, hb⟩ := twoVertex_test_bound hp hp' hK
  refine ⟨C, hC, fun v E hE => ?_⟩
  have hi : IntegrableOn (fun _ : Config 2 (n+1) => (1:ℝ)^2) E :=
    integrableOn_const (lt_of_le_of_lt (measure_mono hE) hK.measure_lt_top).ne
  simpa only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] using
    hb v E hE (fun _ => 1) hi

/-- Small squared mass suffices even when the displacement can vary with
the deleted region. The threshold is independent of `v`. -/
theorem twoVertex_test_small (hp : 0 < p) (hp' : p < 3/2) (hK : IsCompact K)
    {ι : Type*} {l : Filter ι} {w : ι → Config 2 (n+1) → ℝ}
    (hi : ∀ᶠ j in l, IntegrableOn (fun z => (w j z)^2) K)
    (ht : Tendsto (fun j => ∫ z in K, (w j z)^2) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ v : Point 2,
      |∫ z in K, w j z * ∏ i, twoVertex p v (z 0) (Fin.tail z) i| < ε := by
  obtain ⟨C, _, hb⟩ := twoVertex_test_bound hp hp' hK
  have hh := ht.sqrt.const_mul C
  rw [Real.sqrt_zero, mul_zero] at hh
  filter_upwards [hh.eventually_lt_const hε, hi] with j hj hj' v
  exact (hb v K Set.Subset.rfl (w j) hj').trans_lt hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
