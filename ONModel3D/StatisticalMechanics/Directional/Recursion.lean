module

public import ONModel3D.StatisticalMechanics.Directional.Change
public import ONModel3D.StatisticalMechanics.Directional.Pinned

/-! Delete the current vertex before summing the effect of the changes
at its neighbors. Induction controls both oscillations by the same
weighted paths, ising-ii/random.md, lines 93–110. -/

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

theorem pinned_unit (U : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (i : Site) (hf : Continuous F)
    (hr : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (s t : Spin N) :
    |M.pinned U z b σ F i s - M.pinned U z b σ F i t| ≤ 1 := by
  have h (u : Spin N) : M.pinned U z b σ F i u ∈ Set.Icc (0:ℝ) 1 :=
    M.mean_range _ _ _ _ hf hr
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (h t).1).trans (h s).2,
    (sub_le_self _ (h s).1).trans (h t).2⟩

theorem control (hb : 0 ≤ β) (z : M.Record) (σ : SpinConfiguration N)
    (hf : Continuous F) (hS : DependsOn F (S : Set Site)) (hr : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hi : i ∈ U) (b : Boundary N) :
    M.Control (z i) (M.pinned U z b σ F i) (impact (M.coeff z) S U i) := by
  have hk := M.coeff_nonneg hb z
  induction U using Finset.strongInductionOn generalizing i b with
  | _ U ih =>
    by_cases his : i ∈ S
    · have hq := impact_ge_one hk hi his
      have h1 : Real.sqrt M.alpha ≤ 1 := Real.sqrt_le_one.mpr M.alpha_lt.le
      have h (s t : Spin N) := M.pinned_unit U z b σ i hf hr s t
      exact ⟨fun s _ t _ => (h s t).trans hq, fun s t => (h s t).trans
        ((one_le_div M.sqrt_pos).mpr (h1.trans hq))⟩
    have hn (j : Site) := impact_nonneg hk S (U.erase i) j
    have hj (j : Site) (h : j ∈ around U i) (v : Boundary N) :=
      ih _ (Finset.erase_ssubset hi) (mem_erase_of_around h) v
    rw [impact_step hi his]
    constructor
    · intro s hs t ht
      refine M.pinned_oscillation U z b σ hS his s t
        (fun j => M.coeff z i j * impact (M.coeff z) S (U.erase i) j) ?_
      intro j h v
      have he : i ∈ outside (U.erase i) j := mem_outside.mpr
        ⟨adjacent_symm (mem_around.mp h).2,Finset.notMem_erase _ _⟩
      exact M.change_good hb (mem_erase_of_around h) he z v σ hf (hn j) (hj j h v) hs ht
    · intro s t
      have hd := M.pinned_oscillation U z b σ hS his s t
        (fun j => 3 * impact (M.coeff z) S (U.erase i) j)
        (fun j h v => M.change hb (mem_erase_of_around h) z v σ hf (hn j) (hj j h v) i s t)
      refine hd.trans ((le_div_iff₀ M.sqrt_pos).mpr ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (M.cost_coeff hb z i j) (hn j)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
