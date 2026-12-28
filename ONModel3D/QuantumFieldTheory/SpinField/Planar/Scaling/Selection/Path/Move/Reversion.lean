module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Inverse

/-! Use a centered inverse at the target visit only. The inverse
need not be related to the one at the source visit, and the test
point may vary with the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Family ι E V} {g : Family ι X V} {r : Family ι E X} {y : ℕ → κ → X}
    {t : κ → ι}

theorem comp_values (hp : BoundedCoeff l p) (hf : BoundedCoeff l f)
    (h₀ : ∀ i, p i 0 = 0) (hg : ∀ᶠ i in l, (f i).comp (p i) = g i)
    (ha : Tendsto a l (𝓝 0)) (ht : Tendsto t b l)
    (hy : ∀ᶠ m in atTop, y m =O[b] (a ∘ t)) :
    Agree b (a ∘ t) (values (f ∘ t) (values (p ∘ t) y)) (values (g ∘ t) y) := by
  have h₁ := values_comp (bounded_reindex hp ht) (bounded_reindex hf ht)
    (fun i => h₀ (t i)) (ha.comp ht) hy
  refine h₁.trans (Agree.eq fun m => ?_)
  filter_upwards [ht.eventually hg] with i hi
  simp only [values, jet, Function.comp_apply, hi]

theorem id_jet (v : E) {m : ℕ} (hm : 1 ≤ m) :
    (FormalMultilinearSeries.id ℝ E 0).partialSum (m+1) v = v := by
  rw [FormalMultilinearSeries.partialSum, sum_eq_single_of_mem 1
    (mem_range.mpr (Nat.lt_succ_of_le hm))]
  · rfl
  intro i _ hi
  rcases i with _ | i
  · rfl
  rw [FormalMultilinearSeries.id_apply_of_one_lt _ _ _ (by omega : 1 < i+1),
    _root_.zero_apply]

theorem inverse_values (h : Reversion l p r) (ha : Tendsto a l (𝓝 0))
    (ht : Tendsto t b l) {z : ℕ → κ → E}
    (hz : ∀ᶠ m in atTop, z m =O[b] (a ∘ t)) :
    Agree b (a ∘ t) (values (p ∘ t) (values (r ∘ t) z)) z := by
  have h₁ := values_comp (bounded_reindex h.backward ht)
    (bounded_reindex h.forward ht) (fun i => h.origin (t i)) (ha.comp ht) hz
  refine h₁.trans ?_
  intro N
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine IsBigO.of_bound 0 ?_
  filter_upwards [ht.eventually h.right] with i hi
  change ‖((p (t i)).comp (r (t i))).partialSum (m+1) (z m i) - z m i‖ ≤ _
  rw [hi, id_jet _ hm, sub_self, norm_zero, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
