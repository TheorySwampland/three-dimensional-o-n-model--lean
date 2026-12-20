module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Feature
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Uniformly bounded coefficient vectors for the polynomial tests in
continuity/tail.md, lines 11–20, and the approximation in continuity/plane.md,
lines 28–45. Each word is available at every truncation beyond its degree. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Plane

open Filter Matrix QuantumFieldTheory.SpinField.Critical.Tail

variable {X J : Type} [TopologicalSpace X] [Fintype J] {β : ℝ}
    {c : J → C(X, ℝ)} {f g : C(X, ℝ)}

def Represented (β : ℝ) (c : J → C(X, ℝ)) (f : C(X, ℝ)) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ M : ℕ in atTop, ∃ a : Layer.Index J M → ℝ,
    Layer.size a ≤ A ∧ ∀ x, Layer.feature β c M x ⬝ᵥ a = f x

theorem Represented.add (hf : Represented β c f) (hg : Represented β c g) :
    Represented β c (f + g) := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  refine ⟨2 * (A + B), by positivity, ?_⟩
  filter_upwards [ha, hb] with M hm hn
  obtain ⟨a, h₁, he⟩ := hm
  obtain ⟨b, h₂, hd⟩ := hn
  refine ⟨a + b, ?_, fun x => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le_two)
    rw [Layer.size, Layer.size, Layer.size, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => add_sq_le
  · rw [dotProduct_add, he, hd, ContinuousMap.add_apply]

theorem Represented.smul (hf : Represented β c f) (r : ℝ) :
    Represented β c (r • f) := by
  obtain ⟨A, hA, ha⟩ := hf
  refine ⟨r^2 * A, by positivity, ?_⟩
  filter_upwards [ha] with M hm
  obtain ⟨a, h, he⟩ := hm
  refine ⟨r • a, ?_, fun x => ?_⟩
  · simpa only [Layer.size, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum] using
      mul_le_mul_of_nonneg_left h (sq_nonneg r)
  · rw [dotProduct_smul, he, ContinuousMap.smul_apply]

theorem represented_monomial (hβ : 0 < β) (c : J → C(X, ℝ)) {n : ℕ} (w : Fin n → J) :
    Represented β c (Layer.monomial c w) := by
  classical
  have ht : Represented β c (Layer.term β c w) := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [eventually_gt_atTop n] with M hM
    exact ⟨Layer.select w hM, (Layer.size_select w hM).le, Layer.dot_select β c w hM⟩
  simpa only [Layer.term, smul_smul, inv_mul_cancel₀ (Layer.coefficient_pos hβ n).ne',
    one_smul] using ht.smul (Layer.coefficient β n)⁻¹

theorem represented_of_adjoin (hβ : 0 < β) (c : J → C(X, ℝ))
    (hf : f ∈ Algebra.adjoin ℝ (Set.range c)) : Represented β c f := by
  change f ∈ (Algebra.adjoin ℝ (Set.range c)).toSubmodule at hf
  rw [Algebra.adjoin_eq_span] at hf
  refine Submodule.span_induction (p := fun g _ => Represented β c g) ?_ ?_
    (fun _ _ _ _ h₁ h₂ => h₁.add h₂) (fun r _ _ h => h.smul r) hf
  · intro g hg
    have hw : ∃ (n : ℕ) (w : Fin n → J), g = Layer.monomial c w := by
      change g ∈ Submonoid.closure (Set.range c) at hg
      induction hg using Submonoid.closure_induction_left with
      | one => exact ⟨0, Fin.elim0, by simp [Layer.monomial]⟩
      | mul_left x hx y _ ih =>
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨n, w, rfl⟩ := ih
        refine ⟨n + 1, Fin.cons j w, ?_⟩
        rw [Layer.monomial, Layer.monomial, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
    obtain ⟨n, w, rfl⟩ := hw
    exact represented_monomial hβ c w
  · simpa only [zero_smul] using (represented_monomial hβ c (n := 0) Fin.elim0).smul 0

theorem exists_represented_approx [CompactSpace X] (hβ : 0 < β) (c : J → C(X, ℝ))
    (hsep : ∀ x y : X, x ≠ y → ∃ j, c j x ≠ c j y) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), Represented β c g ∧ ‖g - f‖ < ε := by
  let A := Algebra.adjoin ℝ (Set.range c)
  have ha : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨j, hj⟩ := hsep x y hxy
    exact ⟨_, ⟨c j, Algebra.subset_adjoin (Set.mem_range_self j), rfl⟩, hj⟩
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A ha f ε hε
  exact ⟨g, represented_of_adjoin hβ c g.property, hg⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Plane
end
