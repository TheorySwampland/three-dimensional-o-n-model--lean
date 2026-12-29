module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Span

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Soft
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.InnerProductSpace.PiL2
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Summit

/-! A finite-dimensional low projection is represented by bounded
tests on the same row. A single subsequence of the finite coordinates
suffices for all dyadic radii and arbitrary additional exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    {f : F →ₗ[ℝ] E} {p : ℝ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}

def price (p : ℝ) (j : ℕ) : ℝ := ((2:ℝ)^j)^p

theorem price_pos (p : ℝ) (j : ℕ) : 0 < price p j := by
  unfold price
  positivity

private theorem lift (hf : Separates W f) :
    ∃ s : W →ₗ[ℝ] F, ∀ x, project W f (s x) = x := by
  let a := W.orthogonalProjectionOnto.toLinearMap.comp f
  have ha : LinearMap.range a = ⊤ := by
    refine top_unique ?_
    rw [← hf.total (le_refl W)]
    exact Submodule.span_le.mpr fun _ hy => hy
  obtain ⟨s,hs⟩ := a.exists_rightInverse_of_surjective ha
  exact ⟨s,fun x => DFunLike.congr_fun hs x⟩

/-- Limits against a separating family, with the growth constant
derived from the finitely many chosen tests. -/
theorem represent (hf : Separates W f)
    (hb : ∀ A, ∃ C : ℝ, ∀ j, ∀ᶠ i in atTop, |R j i A| ≤ C * price p j)
    (hz : ∀ j A, f A ∈ Wᗮ → Tendsto (fun i => R j i A) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → E), StrictMono φ ∧
      (∀ j, u j ∈ W) ∧ (∃ C : ℝ, ∀ j, ‖u j‖ ≤ C * price p j) ∧
      ∀ j A, Tendsto (fun i => R j (φ i) A) atTop (𝓝 ⟪u j,f A⟫_ℝ) := by
  classical
  obtain ⟨s,hs⟩ := lift hf
  let b := stdOrthonormalBasis ℝ W
  let N := Module.finrank ℝ W
  let Y (k : ℕ × Fin N) (i : ℕ) := R k.1 i (s (b k.2))
  choose C hC using fun l => hb (s (b l))
  obtain ⟨φ,g,hφ,hg⟩ := Mode.collect Y fun k => ⟨_,hC k.2 k.1⟩
  let v (j : ℕ) : W := ∑ l, g (j,l) • b l
  refine ⟨φ,fun j => (v j).val,hφ,fun j => (v j).property,⟨∑ l, C l,?_⟩,?_⟩
  · intro j
    change ‖∑ l, g (j,l) • b l‖ ≤ _
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul,Real.norm_eq_abs,b.orthonormal.1 l,mul_one]
    exact le_of_tendsto (hg (j,l)).abs (hφ.tendsto_atTop.eventually (hC l j))
  intro j A
  let w := project W f A
  have hw : f (A - s w) ∈ Wᗮ := by
    intro y hy
    rw [map_sub,inner_sub_right,sub_eq_zero,real_inner_comm _ y,real_inner_comm _ y,
      ← project_pair (W := W) (u := f) A ⟨y,hy⟩,
      ← project_pair (W := W) (u := f) (s w) ⟨y,hy⟩,hs]
  have ht := tendsto_finsetSum Finset.univ fun l _ =>
    (hg (j,l)).mul_const (b.repr w l)
  have hlim := ((hz j _ hw).comp hφ.tendsto_atTop).add ht
  have he : ⟪(v j).val,f A⟫_ℝ = ∑ l, g (j,l) * b.repr w l := by
    rw [real_inner_comm,← project_pair (W := W) (u := f) A (v j)]
    unfold v
    rw [inner_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [real_inner_smul_right,real_inner_comm,OrthonormalBasis.repr_apply_apply]
  rw [he]
  rw [zero_add] at hlim
  refine hlim.congr fun i => ?_
  have hm := DFunLike.congr_arg ((R j (φ i)).comp s) (b.sum_repr w)
  simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply] at hm
  dsimp only [Function.comp_apply,Y]
  simp only [map_sub,mul_comm (R j (φ i) _)]
  rw [hm,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
