module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Turn
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Finite

/-! Numbering the marks on a finite torus. The sum of the permutation masses of
one circle does not depend on the numbering, nor on the root used to compute it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark

open Finset MeasureTheory Filter
open Fat
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V W : Type} [Fintype V] [Fintype W]

omit [Fintype V] [Fintype W] in
/-- Conjugation of the permutation amounts to relabelling its cycles. -/
theorem sameCycle (e : V ≃ W) (σ : Equiv.Perm V) (v w : V) :
    σ.SameCycle v w ↔ (e.permCongr σ).SameCycle (e v) (e w) := by
  have he (n : ℤ) : (e.permCongr σ ^ n) (e v) = e ((σ ^ n) v) := by
    change (e.permCongrHom σ ^ n) (e v) = _
    rw [← map_zpow]
    change (e.permCongr (σ ^ n)) (e v) = _
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, by rw [he, hn]⟩, fun ⟨n, hn⟩ => ⟨n, e.injective ((he n).symm.trans hn)⟩⟩

theorem cycle_relabel (e : V ≃ W) (σ : Equiv.Perm V) :
    σ ∈ cycles V ↔ e.permCongr σ ∈ cycles W := by
  rw [wheel_same, wheel_same]
  exact ⟨fun h a b => by
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    exact (sameCycle e σ v w).mp (h v w), fun h v w => (sameCycle e σ v w).mpr (h _ _)⟩

/-- Paths from a lattice point back to itself on a finite torus. -/
def base (h : Threshold.BoundaryState β ν) (i j : Fin N) (m : ℕ) (y : Site) :
    Measure (DyadicTorus m → ℝ) :=
  Circle.path Prod.fst (torusTarget (dyadicProjection m)) (Circle.strength h m) i j
    (dyadicProjection m y) (dyadicProjection m y)

theorem base_finite (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (m : ℕ) (y : Site) :
    IsFiniteMeasure (base h i j m y) := Hit.path_finite hij _ _ _

theorem base_nonneg (h : Threshold.BoundaryState β ν) (i j : Fin N) (m : ℕ) (y : Site) :
    ∀ᵐ t ∂base h i j m y, 0 ≤ t := Circle.path_nonneg _ _ _

theorem base_le (h : Threshold.BoundaryState β ν) (i j : Fin N) (m : ℕ) (y : Site) :
    ∀ᵐ t ∂base h i j m y, ∀ x, t x ≤ 1 := Circle.path_below _ _ _

theorem load_root [Nontrivial V] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (m : ℕ) (e : V ≃ Fin (Fintype.card V)) (x : V → Site) (r : V) :
    ∑ σ ∈ cycles V, Circle.load h i j m (x ∘ e.symm) (e.permCongr σ) =
      ∫ t, ∏ v ∈ univ.erase r, t (dyadicProjection m (x v)) ∂base h i j m (x r) := by
  have hn : Nontrivial (Fin (Fintype.card V)) := e.injective.nontrivial
  have h1 : cycles (Fin (Fintype.card V)) =
      Circle.wheels (univ : Finset (Fin (Fintype.card V))) := by
    exact congrArg (fun d => @Circle.wheels _ _ d univ) (Subsingleton.elim _ _)
  refine Eq.trans (sum_equiv (g := Circle.load h i j m (x ∘ e.symm)) e.permCongr
    (cycle_relabel e) (fun _ _ => rfl)) ?_
  rw [h1]
  simp only [Circle.load]
  rw [Circle.mass_root hij _ _ (e r), Function.comp_apply, Equiv.symm_apply_apply]
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact (prod_equiv e (by simp) fun v _ => by rw [Function.comp_apply, Equiv.symm_apply_apply]).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark
end
