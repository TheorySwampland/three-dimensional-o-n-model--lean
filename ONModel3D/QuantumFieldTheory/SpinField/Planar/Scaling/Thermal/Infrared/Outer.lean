module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The outer magnetic word after cutting the inner cube from a large
free graph. Its first absolute moment is controlled by adding the
missing bonds in the two positive second moments. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

/-- The prescribed magnetic windows at time height greater than ten
lie outside the eightfold cube. -/
def Dipole.Distant (A : Dipole) : Prop :=
  ∀ x, ‖x‖ ≤ 8 → A.1 x = 0 ∧ A.2 x = 0

variable {A : Dipole} {R : Row} {s : ℝ} {G : ℝ → ℝ}

theorem Dipole.Distant.outside (h : A.Distant) : A.Outside :=
  fun x hx => h x (hx.trans (by norm_num))

/-- Both the finite support needed by the cut comparison and the
finite supports needed by the magnetic second moments. -/
theorem Row.outer_support (R : Row) (hA : A.Admissible) (hd : A.Distant) (hs : 0 < s) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∉ box k \ box (8 * R.radius s),
      (A.scale s).1 (latticePoint (reciprocal R.n R.pos).val x) = 0 ∧
      (A.scale s).2 (latticePoint (reciprocal R.n R.pos).val x) = 0 := by
  let a := reciprocal R.n R.pos
  have hw := hA.scale hs
  obtain ⟨p, hp⟩ := OrderedPhase.exists_sample_box (inverseMesh a) _ hw.1.1
  obtain ⟨q, hq⟩ := OrderedPhase.exists_sample_box (inverseMesh a) _ hw.2.1
  filter_upwards [eventually_ge_atTop p, eventually_ge_atTop q] with k hpk hqk x hx
  by_cases h : x ∈ box k
  · have hmem : x ∈ box (8 * R.radius s) :=
      of_not_not fun h' => hx (Finset.mem_sdiff.mpr ⟨h, h'⟩)
    have hsmall : ‖s⁻¹ • latticePoint (reciprocal R.n R.pos).val x‖ ≤ 8 := by
      rw [scaled_norm R.pos hs, inv_mul_le_iff₀ (mul_pos (Nat.cast_pos.mpr R.pos) hs), mul_comm]
      have hu := mem_box_norm.mp hmem
      rw [Nat.cast_mul, Nat.cast_ofNat] at hu
      exact hu.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_pos (Nat.cast_pos.mpr R.pos) hs).le) (by norm_num))
    obtain ⟨hu, hv⟩ := hd _ hsmall
    simp only [Dipole.scale, resize_apply _ hs, hu, hv, mul_zero, and_self]
  · have hu := hp x (fun h' => h (Cut.box_subset hpk h'))
    have hv := hq x (fun h' => h (Cut.box_subset hqk h'))
    rw [samplePoint_inverseMesh] at hu hv
    exact ⟨hu, hv⟩

theorem Row.outer_free (hβ : 0 ≤ R.β) (hA : A.Admissible) (hd : A.Distant)
    (hs : 0 < s) (hg : 0 < G s) {D : ℝ}
    (hm : second R.field (resize A.1 s) + second R.field (resize A.2 s) ≤ D * G s) :
    ∀ᶠ k : ℕ in atTop,
      DependsOn (R.test G A s) (box k \ box (8 * R.radius s) : Finset Site) ∧
      (∫ σ, |R.test G A s σ| ∂(XY.freeLaw R.β (box k \ box (4 * R.radius s))).toMeasure) ≤ D := by
  filter_upwards [R.outer_support hA hd hs] with k hk
  constructor
  · intro σ τ he
    rw [test, outer, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
    congr 1
    exact sample_congr _ _ _ _ fun x h => hk x fun hi => h (he x hi)
  · have hw := hA.scale hs
    have hsub : box k \ box (8 * R.radius s) ⊆ box k \ box (4 * R.radius s) :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset (by omega))
    have hu := free_moment_le hβ R.raw R.z _ hw.1 hw.1
      (fun x hx => let h := hk x (mt (@hsub x) hx); ⟨h.1, h.1⟩)
    have hv := free_moment_le hβ R.raw R.z _ hw.2 hw.2
      (fun x hx => let h := hk x (mt (@hsub x) hx); ⟨h.2, h.2⟩)
    simp only [test, outer, ContinuousMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hg)]
    rw [integral_const_mul, inv_mul_le_iff₀ hg, mul_comm (G s)]
    exact (sample_abs_le ..).trans ((add_le_add hu hv).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
