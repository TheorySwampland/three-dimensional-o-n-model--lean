module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignSpin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize

/-! The orthogonal stabilizer in embedding/charge-axis.md, lines 22 and 59.
Mathlib's Cartan–Dieudonné bound uses the codimension of the fixed
subspace. Consequently the common hyperplane intersection of the
resulting reflections is already the entire fixed subspace. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Module Submodule
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem fixed_by_product (l : List (SpinSpace N)) (y : SpinSpace N)
    (h : ∀ v ∈ l, ⟪v, y⟫_ℝ = 0) :
    (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod y = y := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    change (ℝ ∙ v)ᗮ.reflection ((l.map fun w => (ℝ ∙ w)ᗮ.reflection).prod y) = y
    rw [ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    exact reflection_mem_subspace_eq_self
      (mem_orthogonal_singleton_iff_inner_right.mpr (h v List.mem_cons_self))

private theorem normalize_reflections (l : List (SpinSpace N)) {x : SpinSpace N}
    (h : ∀ v ∈ l, ⟪v, x⟫_ℝ = 0) :
    ∃ l' : List (Spin N), (∀ u ∈ l', ⟪u.val, x⟫_ℝ = 0) ∧
      (l'.map Sign.mirror).prod = (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨r,hr,he⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [List.map_cons, List.prod_cons, ← he]
    by_cases hv : v = 0
    · have hid : (ℝ ∙ v)ᗮ.reflection = 1 := by
        apply LinearIsometryEquiv.ext
        intro y
        exact reflection_mem_subspace_eq_self (by simp [hv])
      exact ⟨r, hr, by rw [hid, one_mul]⟩
    let u : Spin N := ⟨NormedSpace.normalize v, by
      rw [Metric.mem_sphere, dist_zero_right, NormedSpace.norm_normalize_eq_one_iff]
      exact hv⟩
    have hu : ℝ ∙ u.val = ℝ ∙ v := span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
    refine ⟨u :: r, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · change ⟪‖v‖⁻¹ • v, x⟫_ℝ = 0
        rw [real_inner_smul_left, h v List.mem_cons_self, mul_zero]
      · exact hr w hw
    · have hm : Sign.mirror u = (ℝ ∙ v)ᗮ.reflection :=
        congrArg (fun K : Submodule ℝ (SpinSpace N) => Kᗮ.reflection) hu
      rw [List.map_cons, List.prod_cons, hm]

theorem reflections_fix_generate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    {x : SpinSpace N} (h : U x = x) :
    ∃ l : List (Spin N), (∀ u ∈ l, ⟪u.val, x⟫_ℝ = 0) ∧ (l.map Sign.mirror).prod = U := by
  let W := (ContinuousLinearMap.id ℝ (SpinSpace N) - U).ker
  obtain ⟨l,hl,he⟩ := U.reflections_generate_dim_aux le_rfl
  let S := span ℝ (Set.range l.get)
  have hs : finrank ℝ S ≤ finrank ℝ Wᗮ := by
    apply le_trans _ hl
    simpa only [Fintype.card_fin, Set.finrank, S] using finrank_range_le_card (R := ℝ) l.get
  have hle : Sᗮ ≤ W := by
    intro y hy
    change y - U y = 0
    rw [he, fixed_by_product l y, sub_self]
    exact List.forall_mem_iff_get.mpr fun k => hy _ (subset_span (Set.mem_range_self k))
  have heq : Sᗮ = W := eq_of_le_of_finrank_le hle (by
    have := S.finrank_add_finrank_orthogonal
    have := W.finrank_add_finrank_orthogonal
    lia)
  have hx : x ∈ Sᗮ := by
    rw [heq]
    exact sub_eq_zero.mpr h.symm
  have hv : ∀ v ∈ l, ⟪v, x⟫_ℝ = 0 :=
    List.forall_mem_iff_get.mpr fun k => hx _ (subset_span (Set.mem_range_self k))
  rw [he]
  exact normalize_reflections l hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
