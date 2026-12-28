module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import Mathlib.Analysis.SpecificLimits.Basic

/-! A cluster law realized at arbitrary real meshes is also realized
on reciprocal integer meshes. For a fixed law the ratio of the probe
norms then detects its exponent at each integer magnification. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

theorem reciprocal_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ (n : ℕ → ℕ) (hn : ∀ j, 0 < n j), Tendsto n atTop atTop ∧
      Tendsto (fun j => law ν S (probeUnit ν S p) (reciprocal (n j) (hn j))) atTop (𝓝 μ) := by
  obtain ⟨a, ha, hl⟩ := hμ
  let n (j : ℕ) := meshRadius (a j)
  have hn (j) : 0 < n j := meshRadius_pos _
  let u (j : ℕ) : Spacing := ⟨(n j : ℝ)⁻¹ / (a j).val,
    div_pos (inv_pos.mpr (Nat.cast_pos.mpr (hn j))) (a j).property⟩
  have hu : Tendsto u atTop (𝓝 (spacing 0)) := by
    have hd : Tendsto (fun j => (a j).val⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨ha, Eventually.of_forall fun j => (a j).property⟩)
    have ht := (tendsto_nat_floor_div_atTop.comp hd).inv₀ one_ne_zero
    rw [inv_one] at ht
    apply tendsto_subtype_rng.mpr
    simp only [spacing, neg_zero, Real.exp_zero]
    refine ht.congr' ?_
    filter_upwards [ha.eventually_le_const zero_lt_one] with j hj
    change ((⌊(a j).val⁻¹⌋₊ : ℝ) / (a j).val⁻¹)⁻¹ =
      (meshRadius (a j) : ℝ)⁻¹ / (a j).val
    rw [meshRadius_eq_floor hj, inv_div, div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have ht := (moving_mesh hν hS hp ha hl hu).1
  rw [show act p (spacing 0) μ = μ from timeAct_zero hν hS hp ⟨a, ha, hl⟩] at ht
  refine ⟨n, hn, meshRadius_tendsto ha, ht.congr fun j => ?_⟩
  exact congrArg (law ν S (probeUnit ν S p)) (Subtype.ext (div_mul_cancel₀ _ (a j).property.ne'))

variable {n : ℕ → ℕ}

theorem reciprocal_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p))
    (hn : ∀ j, 0 < n j) (ht : Tendsto n atTop atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p)
      (reciprocal (n j) (hn j))) atTop (𝓝 μ)) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun j =>
      (probeNorm ν S p (reciprocal (k * n j) (Nat.mul_pos hk (hn j))) /
        probeNorm ν S p (reciprocal (n j) (hn j))) ^ 2 * (k : ℝ) ^ 3)
      atTop (𝓝 ((k : ℝ) ^ (3 - 2 * dimension p μ))) := by
  have ha : Vanishing (fun j => reciprocal (n j) (hn j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hd := (scales_iff hν hS hp hμ).mpr rfl
  have h := (fixed_mesh hν hS hp ha hl (reciprocal k hk)).2
  rw [gain_eq_rpow hν hS hp hμ.1 hd] at h
  have he (j : ℕ) : Dilation.mesh (reciprocal k hk) (reciprocal (n j) (hn j)) =
      reciprocal (k * n j) (Nat.mul_pos hk (hn j)) := by
    apply Subtype.ext
    simp [Dilation.mesh, reciprocal, mul_comm]
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hv : ((reciprocal k hk).val ^ dimension p μ) ^ 2 * (k : ℝ) ^ 3 =
      (k : ℝ) ^ (3 - 2 * dimension p μ) := by
    rw [Real.rpow_sub hk', div_eq_mul_inv, mul_comm, reciprocal,
      Real.inv_rpow hk'.le, inv_pow, mul_comm 2 (dimension p μ),
      ← Real.rpow_mul_natCast hk'.le, ← Real.rpow_natCast (k : ℝ) 3]
    norm_num
  rw [← hv]
  simpa only [he] using (h.pow 2).mul_const ((k : ℝ) ^ 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
