module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Level
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Definition

/-! Every sequence of dyadic radii has a common field limit. The lattice field in
the box normalization is a multiple of the long-wave fluctuation, and the factor
is small against the radius because the box sums diverge, xy/endpoint.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (ScaledLimit)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N} {m : ℕ → ℕ}

theorem mesh_vanishing (hm : Tendsto m atTop atTop) : Vanishing (fun k => mesh (m k)) := by
  have h : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
  exact (h.comp hm).congr fun k => (mesh_val (m k)).symm

/-- The factor between the two normalizations. -/
def factor (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (j : ℕ) : ℝ :=
  ((mesh j).val ^ 3 * (varianceUnit ν hg (mesh j)).val) /
    (inverseMesh (mesh j)).val ^ (-(5 : ℝ) / 2)

theorem inverseMesh_mesh (j : ℕ) : (inverseMesh (mesh j)).val = (2 : ℝ) ^ j := by
  change (mesh j).val⁻¹ = _
  rw [mesh_val, inv_inv]

theorem factor_div (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (j : ℕ) :
    factor hg j / (inverseMesh (mesh j)).val = (Real.sqrt (susceptibility ν (2 ^ j)))⁻¹ := by
  have hr : (0 : ℝ) < 2 ^ j := by positivity
  have hx := susceptibility_pos hg (2 ^ j)
  have h₅ : ((2 : ℝ) ^ j) ^ ((5 : ℝ) / 2) = ((2 : ℝ) ^ j) * Real.sqrt (((2 : ℝ) ^ j) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ j) 3, ← Real.rpow_mul hr.le]
    conv_rhs => rw [← Real.rpow_one_add' hr.le (by norm_num)]
    norm_num
  rw [factor, cell_volume_mul_unit, meshRadius_mesh, inverseMesh_mesh, amplitude, neg_div,
    Real.rpow_neg hr.le, div_inv_eq_mul, h₅, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_mul (by positivity)]
  have := (Real.sqrt_pos.mpr (pow_pos hr 3)).ne'
  have := (Real.sqrt_pos.mpr hx).ne'
  field_simp

theorem factor_small (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hX : Tendsto (susceptibility ν) atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => factor hg (m k) / (inverseMesh (mesh (m k))).val) atTop (𝓝 0) := by
  simp only [factor_div]
  have ht : Tendsto (fun k => 2 ^ m k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hm
  exact (Real.tendsto_sqrt_atTop.comp (hX.comp ht)).inv_tendsto_atTop

theorem scaled_limit (hi : Mesh.Input ν) (h₀ : magnetization ν = 0) (hm : Tendsto m atTop atTop)
    (hl : HasFieldLimit atTop (fun k => ν.map
      (latticeField (varianceUnit ν hi.positive.twoPoint_nonneg) (mesh (m k)))) μ) :
    ScaledLimit ν (fun k => factor hi.positive.twoPoint_nonneg (m k))
      (fun k => inverseMesh (mesh (m k))) μ := by
  refine ⟨hi.reflected, h₀, ?_, hl⟩
  refine tendsto_Ioi_atTop.mpr ?_
  simp only [inverseMesh_mesh]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hm

/-- A common subsequence for the field, its joint moments and their Euclidean invariance. -/
theorem exists_limit (hi : Mesh.Input ν) (hm : StrictMono m) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N), StrictMono k ∧
      HasFieldLimit atTop (fun j => ν.map
        (latticeField (varianceUnit ν hi.positive.twoPoint_nonneg) (mesh (m (k j))))) μ ∧
      RepresentsMoments μ S ∧ IsOSMultiplet S ∧ IsNondegenerate μ := by
  obtain ⟨k, μ, S, W, hk, _, h⟩ := hi.extract (isLatticeField _) (fun j => mesh (m j))
    (mesh_vanishing hm.tendsto_atTop)
  exact ⟨k, μ, S, hk, h.convergence, h.moments, h.os, h.nondegenerate⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
