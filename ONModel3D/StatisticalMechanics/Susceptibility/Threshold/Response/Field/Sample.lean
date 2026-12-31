module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Read a compactly supported vector test as a finite complex magnetic
sum on every reciprocal lattice. Both its support multiplier and its
coefficient bound are independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field

open PhaseDiagram Synchronous Window QuantumFieldTheory.SpinField Critical Planar.Scaling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped ComplexConjugate InnerProductSpace

variable {R d : ℕ} {g : SpinTest 2} {S : LatticeFamily}

def sample (g : SpinTest 2) (R : ℕ) (x : Site) : SpinSpace 2 :=
  g (latticePoint (R:ℝ)⁻¹ x)

theorem support (hg : HasCompactSupport ⇑g) :
    ∃ d : ℕ, ∀ R : ℕ, 0 < R → ∀ x ∉ box (side d R), sample g R x = 0 := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.exists_norm_le
  obtain ⟨d, hd⟩ := exists_nat_gt r
  refine ⟨d, fun R hR x hx => ?_⟩
  by_contra h
  apply hx
  have hu : ‖latticePoint (reciprocal R hR).val x‖ ≤ r := hr _ (subset_tsupport _ h)
  rw [norm_sample_site, reciprocal, inv_mul_le_iff₀ (Nat.cast_pos.mpr hR)] at hu
  rw [mem_box_norm, side, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_left
    (hd.le.trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _))

def weight (g : SpinTest 2) (d R : ℕ) : Weight d R :=
  fun i => conj (XY.complexCoord (sample g R i.val))

theorem weight_bound (g : SpinTest 2) (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ i, ‖weight g d (2^n) i‖ ≤ D := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖g x‖ ≤ D :=
    ⟨_, (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℝ g 0),
      SchwartzMap.norm_le_seminorm ℝ g⟩
  refine ⟨D, hD.1, fun n i => ?_⟩
  rw [weight, Complex.norm_conj, LinearIsometryEquiv.norm_map]
  exact hD.2 _

theorem read (hS : IsRawField S) (hR : 0 < R)
    (hs : ∀ x ∉ box (side d R), sample g R x = 0) (σ : SpinConfiguration 2) :
    S (reciprocal R hR) σ g = ((R:ℝ)^3)⁻¹ * (phase (weight g d R) σ).re := by
  have ht := ((hS (reciprocal R hR)).2 σ g).tsum_eq.symm
  simp only [reciprocal, mul_one, inv_pow] at ht
  rw [reciprocal, ht, tsum_eq_sum (s := box (side d R)), ← Finset.sum_coe_sort,
    phase, Complex.re_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change _ * ⟪sample g R i.val, (σ i.val).val⟫_ℝ = _
    rw [← XY.complexCoord.inner_map_map, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      RCLike.re_eq_complex_re, mul_comm (XY.complexCoord (σ i.val).val)]
    rfl
  · intro x hx
    change _ * ⟪sample g R x, (σ x).val⟫_ℝ = _
    rw [hs x hx, inner_zero_left, mul_zero]

theorem read_power (hS : IsRawField S) (hR : 0 < R)
    (hs : ∀ x ∉ box (side d R), sample g R x = 0) (z : ℝ) (m : ℕ) :
    (fun σ => ((z • S (reciprocal R hR) σ) g)^m) =
    ⇑(((z / (R:ℝ)^3)^m) • realPower (weight g d R) m) := by
  funext σ
  change (z * S (reciprocal R hR) σ g)^m = _
  rw [read hS hR hs, ContinuousMap.smul_apply, smul_eq_mul, realPower_apply,
    ← mul_assoc, div_eq_mul_inv, mul_pow]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field
end
