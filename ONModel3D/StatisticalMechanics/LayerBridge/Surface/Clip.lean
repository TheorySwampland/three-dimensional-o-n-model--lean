module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Boundary
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Dropped
import Mathlib.Tactic.Ring

/-! Fix the discarded boundary spins to a common value and retain a
continuous test of the selected sites, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory

variable {N : ℕ+}

theorem exists_clipped (β : ℝ) (L : ℕ) (hL : 0 < L) (S : Finset Site)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    ∃ F : C(SpinConfiguration N,ℝ), DependsOn (⇑F) (S : Set Site) ∧
      ∀ σ, |likelihood β (box L) μ ν σ - F σ| ≤ 24 * |β| * (boundary L \ S).card := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let D := boundary L \ S
  let T (σ : SpinConfiguration N) := fillRegion D σ (fun _ => s)
  have hc : Continuous T :=
    (continuous_fillRegion D).comp
      (continuous_id.prodMk (continuous_const (y := fun _ : ↥D => s)))
  refine ⟨⟨_, (continuous_likelihood β (box L) μ ν).comp hc⟩, ?_, ?_⟩
  · intro σ τ he
    apply likelihood_boundary β L hL μ ν
    intro x hx
    by_cases hd : x ∈ D
    · simp only [T, fillRegion, dite_eq_left hd]
    · have hs : x ∈ S := by_contra fun hn => hd (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
      simp only [T, fillRegion, dite_eq_right hd, he x hs]
  · intro σ
    have he (x : Site) (_ : x ∈ box L) (hd : x ∉ D) : σ x = T σ x := by
      simp only [T, fillRegion, dite_eq_right hd]
    change |likelihood β (box L) μ ν σ - likelihood β (box L) μ ν (T σ)| ≤ 24 * |β| * D.card
    rw [likelihood, likelihood, sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (window_change β (box L) D μ σ (T σ) he)
      (window_change β (box L) D ν σ (T σ) he)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
