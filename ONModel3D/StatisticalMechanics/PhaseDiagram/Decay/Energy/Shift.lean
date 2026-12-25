module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! Iterated finite differences of a smooth function are bounded by the
derivative of the same order, used for the test functions of
summable/laplacian.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Iterated forward differences with the given displacements. -/
def shifts {E : Type} [Sub E] : List V → (V → E) → V → E
  | [], f => f
  | v :: l, f => fun x => shifts l f (x+v) - shifts l f x

theorem shifts_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : List V)
    {f : V → E} (hf : Differentiable ℝ f) :
    Differentiable ℝ (shifts l f) ∧ fderiv ℝ (shifts l f) = shifts l (fderiv ℝ f) := by
  induction l with
  | nil => exact ⟨hf,rfl⟩
  | cons v l ih =>
    have h1 : Differentiable ℝ fun x => shifts l f (x+v) :=
      ih.1.comp (differentiable_id.add_const v)
    refine ⟨h1.sub ih.1,?_⟩
    funext x
    change fderiv ℝ (fun x => shifts l f (x+v) - shifts l f x) x = _
    rw [fderiv_fun_sub (h1 x) (ih.1 x),fderiv_comp_add_right,ih.2]
    rfl

theorem shifts_bound (l : List V) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {M : ℝ}, ContDiff ℝ l.length f →
    (∀ x, ‖iteratedFDeriv ℝ l.length f x‖ ≤ M) → ∀ x, ‖shifts l f x‖ ≤ M * (l.map norm).prod := by
  induction l with
  | nil =>
    intro E _ _ f M _ hM x
    simpa [shifts] using hM x
  | cons v l ih =>
    intro E _ _ f M hf hM x
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    obtain ⟨h1,h2⟩ := shifts_deriv l hd
    have h3 := ih (f := fderiv ℝ f) (M := M)
      (hf.fderiv_right (by simp)) (fun y => by
        rw [norm_iteratedFDeriv_fderiv]
        exact hM y)
    have h4 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := shifts l f)
      (fun y _ => h1 y) (fun y _ => by rw [h2]; exact h3 y) (Set.mem_univ x) (Set.mem_univ (x+v))
    rw [add_sub_cancel_left] at h4
    rw [List.map_cons,List.prod_cons]
    exact h4.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
