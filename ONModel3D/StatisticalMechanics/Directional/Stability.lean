module

public import ONModel3D.StatisticalMechanics.Directional.Recursion
public import ONModel3D.StatisticalMechanics.Directional.Exterior

/-! For a fixed record, change all true exterior endpoints. Holes in
the region correspond to previously read spins and keep their common
values. The envelope is independent of both exterior assignments and
of the test. See ising-ii/random.md, lines 108–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}

theorem stability (hb : 0 ≤ β) (hu : U ⊆ B) (z : M.Record)
    (hfix : ∀ i ∈ U, ∀ j ∈ B, j ∉ U → b (i,j) = b' (i,j)) (σ : SpinConfiguration N)
    (hf : Continuous F) (hS : DependsOn F (S : Set Site)) (hr : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    |M.mean U z b σ F - M.mean U z b' σ F| ≤ M.price B S z := by
  have hk := M.coeff_nonneg hb z
  let d := fun i => 3 * impact (M.coeff z) S B i
  have hd (i : Site) : 0 ≤ d i := mul_nonneg (by norm_num) (impact_nonneg hk _ _ _)
  refine (exterior_difference hu (fun v => M.mean U z v σ F) d hd b b' hfix
    (fun _ _ hv => M.mean_agree z hv σ F) ?_).trans_eq ?_
  · intro i hi j _ v
    exact (M.change hb hi z v σ hf (impact_nonneg hk _ _ _) (M.control hb z σ hf hS hr hi v)
      j (b (i,j)) (b' (i,j))).trans (mul_le_mul_of_nonneg_left
        (impact_mono hk _ hu i) (by norm_num))
  · unfold d price
    rw [← Finset.mul_sum,← mul_assoc]
    norm_num

theorem stability_full (hb : 0 ≤ β) (B : Finset Site) (z : M.Record) (b b' : Boundary N)
    (σ : SpinConfiguration N) (hf : Continuous F) (hS : DependsOn F (S : Set Site))
    (hr : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    |M.mean B z b σ F - M.mean B z b' σ F| ≤ M.price B S z :=
  M.stability hb (Finset.Subset.refl B) z (fun _ _ _ h hn => (hn h).elim) σ hf hS hr

theorem stability_mean (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (x : SpinConfiguration N) (B S : Finset Site) (z : M.Record)
        (v w : M.Record → Boundary N) (σ : M.Record → SpinConfiguration N)
        (f : M.Record → SpinConfiguration N → ℝ),
        (∀ r, Continuous (f r)) → (∀ r, DependsOn (f r) (S : Set Site)) →
        (∀ r s, f r s ∈ Set.Icc (0:ℝ) 1) →
        avg (M.draw x) B z (fun r =>
          |M.mean B r (v r) (σ r) (f r) - M.mean B r (w r) (σ r) (f r)|) ≤
            C * ∑ y ∈ S, Real.exp (-c * (depth B y:ℝ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := M.price_mean hb
  refine ⟨C,c,hC,hc,?_⟩
  intro x B S z v w σ f hf hd hr
  exact le_trans (avg_mono (p := M.draw x) (fun i a => (M.prob_pos (x i) a).le) B z
    (fun r => M.stability_full hb B r (v r) (w r) (σ r) (hf r) (hd r) (hr r))) (h x B S z)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
