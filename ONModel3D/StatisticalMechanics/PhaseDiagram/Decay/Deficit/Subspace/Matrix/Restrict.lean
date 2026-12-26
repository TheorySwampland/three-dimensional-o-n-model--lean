module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Weight

/-! Rectangular restrictions, relabelling and composition in the matrix bound on a table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {e : α → β} {c : ℝ}

/-- A sum with a vector extended by zero. -/
theorem sum_extend (he : Function.Injective e) (u : α → ℝ) (f : β → ℝ → ℝ)
    (hf : ∀ b, f b 0 = 0) :
    ∑ b, f b (Function.extend e u 0 b) = ∑ a, f (e a) (u a) := by
  classical
  refine (sum_subset (subset_univ (univ.image e)) ?_).symm.trans ?_
  · intro b _ hb
    have hn : ¬ ∃ a, e a = b := by simpa using hb
    rw [Function.extend_apply' _ _ _ hn]
    exact hf b
  · rw [sum_image he.injOn]
    exact sum_congr rfl fun a _ => by rw [he.extend_apply]

theorem size_extend (he : Function.Injective e) (u : α → ℝ) :
    size (Function.extend e u 0) = size u :=
  congrArg Real.sqrt (sum_extend he u (fun _ x => x^2) fun _ => by norm_num)

theorem size_restrict (he : Function.Injective e) (u : β → ℝ) :
    size (fun a => u (e a)) ≤ size u := by
  classical
  refine Real.sqrt_le_sqrt (sum_le_sum_of_injOn e he.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _))

/-- Rectangular restrictions preserve an operator bound. -/
theorem bound_restrict {f : γ → δ} (he : Function.Injective e) (hf : Function.Injective f)
    {M : β → δ → ℝ} (h : Bound M c) :
    Bound (fun a b => M (e a) (f b)) c := by
  refine ⟨h.1, fun u v => ?_⟩
  have hh := h.2 (Function.extend e u 0) (Function.extend f v 0)
  rw [size_extend he, size_extend hf] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  rw [sum_extend he u (fun i x => ∑ j, M i j * x * Function.extend f v 0 j)
    (fun _ => by simp)]
  exact sum_congr rfl fun a _ => (sum_extend hf v (fun j x => M (e a) j * u a * x)
    (fun _ => by simp)).symm

variable {I J V W : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    [DecidableEq I] [DecidableEq J]

/-- The same restriction combined with relabelling the two sets of slots. -/
theorem bend_restrict (p : I ≃ J) (s : J → Prop) [DecidablePred s]
    (w : J → V → W) (hw : ∀ j, Function.Injective (w j)) {F : (I → W) → ℝ}
    {G : (J → V) → ℝ} (he : ∀ x, F (fun i => w (p i) (x (p i))) = G x)
    (h : Bound (bend (fun i => s (p i)) F) c) : Bound (bend s G) c := by
  let left (x : {j // s j} → V) (i : {i // s (p i)}) :=
    w (p i) (x ⟨p i, i.property⟩)
  let right (x : {j // ¬ s j} → V) (i : {i // ¬ s (p i)}) :=
    w (p i) (x ⟨p i, i.property⟩)
  have hl : Function.Injective left := by
    intro x y hxy
    funext j
    obtain ⟨j, hj⟩ := j
    obtain ⟨i, rfl⟩ := p.surjective j
    exact hw _ (congrFun hxy ⟨i, hj⟩)
  have hr : Function.Injective right := by
    intro x y hxy
    funext j
    obtain ⟨j, hj⟩ := j
    obtain ⟨i, rfl⟩ := p.surjective j
    exact hw _ (congrFun hxy ⟨i, hj⟩)
  refine Eq.mp ?_ (bound_restrict hl hr h)
  congr 1
  funext x y
  rw [bend, bend, ← he]
  refine congrArg F (funext fun i => ?_)
  by_cases hi : s (p i)
  · rw [dite_eq_left hi, dite_eq_left hi]
  · rw [dite_eq_right hi, dite_eq_right hi]

theorem act_relabel (p : I ≃ J) (M : J → V → V → ℝ)
    {F : (I → V) → ℝ} {G : (J → V) → ℝ} (h : ∀ x, F (x ∘ p) = G x)
    (x : J → V) : act (M ∘ p) F (x ∘ p) = act M G x := by
  classical
  let e : (J → V) ≃ (I → V) := p.symm.arrowCongr (Equiv.refl V)
  rw [act, act, ← e.sum_comp]
  refine sum_congr rfl fun y _ => congrArg₂ (· * ·) ?_ (h y)
  exact p.prod_comp fun j => M j (x j) (y j)

theorem act_comp (M N : J → V → V → ℝ) (F : (J → V) → ℝ) :
    act M (act N F) = act (fun j x y => ∑ z, M j x z * N j z y) F := by
  funext x
  simp only [act, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum, sum_mul]
  exact sum_congr rfl fun z _ => by rw [prod_mul_distrib, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
