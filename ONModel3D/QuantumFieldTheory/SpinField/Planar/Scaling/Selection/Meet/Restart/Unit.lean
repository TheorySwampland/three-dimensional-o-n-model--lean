module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The raw lattice restart can use its own box normalization. Given
any probe cluster there is a common sequence of odd meshes on which
the two field units differ by a single limiting positive factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}

def boxUnit (hν : IsFreeBoundaryState betaChi ν) : Spacing → Spacing :=
  varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg

theorem box_factor (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) :
    (boxUnit hν (mesh L)).val =
      Real.sqrt ((width L:ℝ)^3 / boxSum ν (width L)) := by
  have hw : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hb : 0 < boxSum ν (width L) :=
    susceptibility_pos (Mesh.input_of_free hν).positive.twoPoint_nonneg _
  have hp := (boxUnit hν (mesh L)).property
  rw [← Real.sqrt_sq hp.le]
  apply congrArg Real.sqrt
  change (amplitude ν (meshRadius (mesh L)) / (mesh L).val^3)^2 = _
  have he : meshRadius (mesh L) = width L := meshRadius_reciprocal _ (width_pos _)
  rw [he]
  change ((Real.sqrt ((width L:ℝ)^3 * boxSum ν (width L)))⁻¹ / ((width L:ℝ)⁻¹)^3)^2 = _
  rw [div_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem box_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ (c : Spacing) (L : ℕ → ℕ), Tendsto L atTop atTop ∧
      Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (L i))) atTop (𝓝 μ) ∧
      Tendsto (fun i => law ν S (boxUnit hν) (mesh (L i))) atTop
        (𝓝 (μ.map (fun ω => c.val • ω))) := by
  obtain ⟨M,hM,hl⟩ := odd_cluster hν hS hp hμ
  obtain ⟨A,B,hA,_,hb⟩ := probe_comparable hν hS hp
  let d (j : ℕ) := (boxUnit hν (mesh (M j))).val * probeNorm ν S p (mesh (M j))
  have ht : Tendsto (fun j => mesh (M j)) atTop atBot :=
    (Ratio.tendsto_atBot_of_vanishing mesh_limit).comp hM
  have he : ∀ᶠ j in atTop, d j ∈ Set.Icc A B := ht.eventually hb
  obtain ⟨c,hc,k,hk,hd⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  refine ⟨⟨c,hA.trans_le hc.1⟩,M ∘ k,hM.comp hk.tendsto_atTop,hl.comp hk.tendsto_atTop,
    (tendsto_map_smul (hl.comp hk.tendsto_atTop) hd).congr' ?_⟩
  filter_upwards [(ht.comp hk.tendsto_atTop).eventually (probe_pos hν hS hp)] with i hi
  exact (law_change_probe ν hS (boxUnit hν) hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
