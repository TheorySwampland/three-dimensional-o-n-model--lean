module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import Mathlib.Tactic.FieldSimp

/-! Realize the given cluster at reciprocal odd widths. The magnetic
unit is recomputed from the same probe at each rounded mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

def mesh (L : ℕ) := reciprocal (width L) (width_pos _)

theorem mesh_limit : Vanishing mesh :=
  vanishing_reciprocal (r := width) (fun _ _ h => by unfold width; omega) width_pos

theorem round (n : ℕ → ℕ) (hn : ∀ j, 0 < n j) (ht : Tendsto n atTop atTop) :
    ∃ (L : ℕ → ℕ) (u : ℕ → Spacing), Tendsto L atTop atTop ∧
      (∀ j, 1 ≤ (u j).val) ∧ Tendsto (fun j => (u j).val) atTop (𝓝 1) ∧
      ∀ j, Dilation.mesh (u j) (reciprocal (n j) (hn j)) = mesh (L j) := by
  let L j := (n j - 1)/2
  let u (j : ℕ) : Spacing := ⟨(n j:ℝ) / width (L j),
    div_pos (Nat.cast_pos.mpr (hn _)) (Nat.cast_pos.mpr (width_pos _))⟩
  have hl : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [ht.eventually_ge_atTop (2*N+1)] with j hj
    unfold L
    omega
  have hu (j) : 1 ≤ (u j).val := (one_le_div (Nat.cast_pos.mpr (width_pos (L j)))).mpr
    (Nat.cast_le.mpr (by have := hn j; unfold width L; omega))
  refine ⟨L,u,hl,hu,?_,?_⟩
  · have hm : Tendsto (fun j => 1+(width (L j):ℝ)⁻¹) atTop (𝓝 1) := by
      have hh := (mesh_limit.comp hl).const_add (1:ℝ)
      rw [add_zero] at hh
      exact hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm hu fun j => ?_
    have hx : (n j:ℝ) ≤ (width (L j):ℝ)+1 := by
      exact_mod_cast (show n j ≤ width (L j)+1 by unfold width L; omega)
    have hw : 0 < (width (L j):ℝ) := Nat.cast_pos.mpr (width_pos _)
    change (n j:ℝ) / (width (L j):ℝ) ≤ _
    rw [div_le_iff₀ hw,add_mul,one_mul,inv_mul_cancel₀ hw.ne']
    exact hx
  intro j
  apply Subtype.ext
  change (n j:ℝ) / width (L j) * (n j:ℝ)⁻¹ = (width (L j):ℝ)⁻¹
  have hh : 0 < (n j:ℝ) := Nat.cast_pos.mpr (hn j)
  field_simp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2}

theorem odd_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      Tendsto (fun j => law ν S (probeUnit ν S p) (mesh (L j))) atTop (𝓝 μ) := by
  obtain ⟨n,hn,ht,hl⟩ := Equator.Law.reciprocal_cluster hν hS hp hμ
  obtain ⟨L,u,hL,hu,hu',he⟩ := round n hn ht
  have ha : Vanishing (fun j => reciprocal (n j) (hn j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  refine ⟨L,hL,(Equator.Orbit.above hν hS hp ha hl (u := u) hu hu').1.congr fun j => ?_⟩
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
