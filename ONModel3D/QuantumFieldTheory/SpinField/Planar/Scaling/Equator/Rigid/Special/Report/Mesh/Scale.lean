module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! Uniform price of converting a fixed physical mesh to magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open NonGaussian
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {ε : ℝ}

private theorem volume_bound (hν : IsFreeBoundaryState betaChi ν)
    (hε : 0 < ε) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hl : n*ε ≤ (m:ℝ)) :
    (n:ℝ)^3 * boxSum ν n ≤
      Critical.slidingConstant / ε^5 * ((n*ε)^3 * boxSum ν m) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le hmn
  have hb := Critical.slidingConstant_pos
  have hp := Threshold.boxSum_pos hν m
  have hs := Threshold.boxSum_scale hν hm hmn
  rw [← mul_div_assoc] at hs
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hs)
    (pow_nonneg hn.le 3)).trans ?_
  calc
    _ ≤ (n:ℝ)^3 * (Critical.slidingConstant * boxSum ν m / (n*ε)^2 * n^2) := by
      gcongr
    _ = _ := by field_simp

theorem amplitude_bound (hν : IsFreeBoundaryState betaChi ν)
    (hε : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Grid.normalization ν ((n:ℝ)*ε) ≤ C * Critical.amplitude ν n := by
  have hb := Critical.slidingConstant_pos
  refine ⟨Real.sqrt (Critical.slidingConstant / ε^5), by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε)), eventually_gt_atTop 0] with n he hn
  have hl := (div_le_iff₀ hε).mp he
  let m := 2 * ⌊(n:ℝ)*ε⌋₊
  have hm : 0 < m := Nat.mul_pos two_pos (Nat.floor_pos.mpr hl)
  have hf : 1 ≤ (⌊(n:ℝ)*ε⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hl
  have hi : n*ε ≤ (m:ℝ) := by
    unfold m
    push_cast
    linarith [Nat.lt_floor_add_one ((n:ℝ)*ε), hf]
  have hmn : m ≤ n := by
    suffices (m:ℝ) ≤ n by exact_mod_cast this
    unfold m
    push_cast
    nlinarith [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*ε)]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := Threshold.boxSum_pos hν m
  have hp' := Threshold.boxSum_pos hν n
  rw [Grid.normalization, Critical.amplitude, ← Threshold.boxSum_eq, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm _ (Real.sqrt (Critical.slidingConstant / ε ^ 5)),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (volume_bound hν hε hm hmn hi)

private theorem mesh_radius {n : ℕ} (hn : 0 < n) : meshRadius (mesh n) = n := by
  have h : (mesh n).val ≤ 1 := by
    rw [mesh_val hn,inv_le_one₀ (by positivity)]
    exact_mod_cast hn
  rw [meshRadius_eq_floor h,mesh_val hn,inv_inv,Nat.floor_natCast]

theorem conversion_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (w : Spacing) (hε : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let e := mesh n
      let z := Collision.adjust w (probeUnit ν S p)
      Grid.normalization ν ((n:ℝ)*ε) / (e.val^3 * (z e).val) ∈ Set.Icc 0 C := by
  obtain ⟨C,hC,hc⟩ := amplitude_bound hν hε hu
  obtain ⟨_,U,_,hU,h⟩ := probe_comparable hν hS hp
  have ht := Ratio.tendsto_atBot_of_vanishing mesh_vanishing
  have hw : 0 < w.val := w.property
  refine ⟨C*U/w.val,by positivity,?_⟩
  filter_upwards [hc, ht.eventually h, ht.eventually (probe_pos hν hS hp),
    eventually_gt_atTop 0] with n hn hb hj hn'
  let e := mesh n
  let z := probeUnit ν S p
  have he : 0 < e.val := e.property
  have hz : 0 < (z e).val := (z e).property
  have hv : (varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg e).val ≤
      U * (z e).val := by
    unfold z
    rw [probeUnit, dite_eq_left (show 0 < probeNorm ν S p e from hj)]
    change _ ≤ U * (probeNorm ν S p e)⁻¹
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hj).mpr hb.2
  have hi := mul_le_mul_of_nonneg_left hv (pow_pos he 3).le
  rw [cell_volume_mul_unit, mesh_radius hn'] at hi
  change Grid.normalization ν ((n:ℝ)*ε) / (e.val^3 * (w.val * (z e).val)) ∈ _
  refine ⟨div_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity),
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  exact (hn.trans (mul_le_mul_of_nonneg_left hi hC.le)).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
end
