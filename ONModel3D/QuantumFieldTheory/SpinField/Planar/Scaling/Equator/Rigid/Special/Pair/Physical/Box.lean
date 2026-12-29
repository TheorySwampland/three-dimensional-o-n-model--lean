module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Box.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Extract

/-! Use the actual two-sided magnetic box to convert the magnetic unit at a fixed physical width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical Filter NonGaussian Collision MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ → ℕ} {ε : ℝ}


open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh

private theorem conversion_eq (ν : Collision.State) (z : UnitFn) {N : ℕ} (hN : 0 < N) (ε : ℝ) :
    Report.Mesh.conversion ν z (mesh N) ((N:ℝ)*ε) =
      (Real.sqrt (ε^3 * ((mesh N).val^3 * ((z (mesh N)).val^2 *
        boxSum ν (2 * ⌊(N:ℝ)*ε⌋₊)))))⁻¹ := by
  have he := (mesh N).property
  have hz := (z (mesh N)).property
  rw [Report.Mesh.conversion,Grid.normalization,div_eq_mul_inv,← mul_inv]
  congr 1
  rw [mul_comm,← Real.sqrt_sq (mul_nonneg (pow_nonneg he.le 3) hz.le),
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have h : (mesh N).val * N = 1 := by
    rw [mesh_val hN,inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne']
  calc
    _ = ((mesh N).val*N)^3 * (ε^3 * ((mesh N).val^3 * ((z (mesh N)).val^2 *
        boxSum ν (2 * ⌊(N:ℝ)*ε⌋₊)))) := by ring
    _ = _ := by rw [h,one_pow,one_mul]

theorem conversion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hε : 0 < ε) :
    0 < mass Q ε ∧
    Tendsto (fun i => Report.Mesh.conversion ν (probeUnit ν S p) (mesh (n i)) ((n i:ℝ)*ε))
      atTop (𝓝 (Real.sqrt (ε^3 * mass Q ε))⁻¹) := by
  obtain ⟨hm,ht⟩ := mass_limit hν hS hp hn hl hε
  refine ⟨hm,((ht.const_mul (ε^3)).sqrt.inv₀ (by positivity)).congr' ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (conversion_eq ν _ hi ε).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
