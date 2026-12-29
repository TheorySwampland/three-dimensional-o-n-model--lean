module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Trial.Local
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Insert one Cartesian polynomial factor on a single leg. All
support conditions are inherited by the modified angular trial. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open Critical QFTInfra.Foundation
open scoped Topology


variable {U : Set (Point 2)} {n : ℕ} {g : Fin n → RealTest}

theorem Trial.coord (h : Trial U g) (i : Fin n) (j : Fin 3) :
    ∃ f : Fin n → RealTest, Trial U f ∧ tsupport (tensor f) ⊆ tsupport (tensor g) ∧
      ∀ z, tensor f z = z i j * tensor g z := by
  let P : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let f k := if k = i then SchwartzMap.smulLeftCLM ℝ P (g k) else g k
  have he (k) (x : Point 2) : f k x = (if k = i then x j else 1) * g k x := by
    unfold f
    split
    · rw [SchwartzMap.smulLeftCLM_apply_apply P.hasTemperateGrowth]
      rfl
    rw [one_mul]
  have hs (k) : tsupport ⇑(f k) ⊆ tsupport ⇑(g k) := by
    refine closure_mono ?_
    intro x hx
    exact fun hz => hx (by rw [he,hz,mul_zero])
  have ht (z) : tensor f z = z i j * tensor g z := by
    simp only [tensor,he,Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single i]
    · simp only [ite_eq_left]
    · intro k _ hk
      exact ite_eq_right hk
    exact fun h' => (h' (Finset.mem_univ _)).elim
  refine ⟨f,⟨fun k => (h.compact k).isCompact.of_isClosed_subset
    (isClosed_tsupport _) (hs k),fun k => (hs k).trans (h.inside k),
    fun k l hkl => (h.separated hkl).mono (hs k) (hs l)⟩,?_,ht⟩
  refine closure_mono ?_
  intro z hz
  exact fun hg => hz (by rw [ht,hg,mul_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
