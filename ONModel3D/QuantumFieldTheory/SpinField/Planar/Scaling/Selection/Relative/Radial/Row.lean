module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Preparation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Realize arbitrary directions in a finite energy space by actual
template rows. Their projection is exact at every tolerance. The
representatives themselves tend to the requested vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial

open Filter Module
open Uniqueness.Rank.Radial.Projection (Table Preparation combine)
open scoped Topology InnerProductSpace

variable {Y I κ ι : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {W : Submodule ℝ Y} [FiniteDimensional ℝ W] {u : I → Y}
    [Fintype κ] {b : OrthonormalBasis κ ℝ W} {ε : ℝ} (t : Table u W b ε)

def row (v : W) : I →₀ ℝ := ∑ i, b.repr v i • t.row i

theorem combine_row (v : W) :
    combine u (row t v) = ∑ i, b.repr v i • t.vector i := by
  change Finsupp.linearCombination ℝ u (row t v) = _
  rw [row,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

theorem projection (v : W) : W.orthogonalProjectionOnto (combine u (row t v)) = v := by
  rw [combine_row,map_sum]
  simp only [map_smul,Table.vector,t.projection,b.sum_repr]

theorem row_pair (v z : W) :
    ⟪combine u (row t v),z.val⟫_ℝ = ⟪v,z⟫_ℝ := by
  rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_right z,projection]

include t in
theorem functional (v : Basis ι ℝ W) (a : ι → ℝ) :
    ∃ c : I →₀ ℝ, ∀ j, ⟪combine u c,(v j).val⟫_ℝ = a j := by
  let L := (v.constr ℝ a).toContinuousLinearMap
  refine ⟨row t ((InnerProductSpace.toDual ℝ W).symm L),?_⟩
  intro j
  rw [row_pair,InnerProductSpace.toDual_symm_apply]
  exact v.constr_basis ℝ a j

def tolerance (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tends (s : ∀ n, Table u W b (tolerance n)) (v : W) :
    Tendsto (fun n => combine u (row (s n) v)) atTop (𝓝 v.val) := by
  have ht (i : κ) : Tendsto (fun n => (s n).vector i) atTop (𝓝 (b i).val) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => ((s n).close i).le) tolerance_zero
  simp_rw [combine_row]
  have hs : (∑ i, b.repr v i • (b i).val) = v.val := by
    simpa only [map_sum,map_smul] using! congrArg W.subtypeL (b.sum_repr v)
  conv_rhs => rw [← hs]
  exact tendsto_finsetSum _ fun i _ => (ht i).const_smul _

variable {T : Y →L[ℝ] Y} {D : Set ℝ}

omit [FiniteDimensional ℝ W] in
theorem representatives (a : Preparation T W u D) :
    ∃ f : ℕ → W → I →₀ ℝ, ∀ v : W,
      (∀ n, ∀ z : W, ⟪combine u (f n v),z.val⟫_ℝ = ⟪v,z⟫_ℝ) ∧
      Tendsto (fun n => combine u (f n v)) atTop (𝓝 v.val) := by
  let := a.finite
  let s := fun n => (a.rows _ (tolerance_pos n)).some
  exact ⟨fun n => row (s n),fun v => ⟨fun n => row_pair (s n) v,tends s v⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial
end
