module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Strip

/-! A change of numbering of the marks, and passage from the density estimates to the
large tori, at fixed lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {n R L : ℕ} {V W : Type}

theorem crowded_comp (κ : ℝ) (R : ℕ) (e : V ≃ W) (x : W → Site) :
    Crowded κ R (x ∘ e) ↔ Crowded κ R x := by
  constructor
  · rintro ⟨k, l, hkl, a, ha⟩
    exact ⟨e k, e l, e.injective.ne hkl, a, ha⟩
  · rintro ⟨k, l, hkl, a, ha⟩
    exact ⟨e.symm k, e.symm l, e.symm.injective.ne hkl, a, by simpa using ha⟩

theorem permCongr_ne (e : V ≃ W) {σ : Equiv.Perm V} (hσ : ∀ v, σ v ≠ v) :
    ∀ w, e.permCongr σ w ≠ w := by
  intro w
  rw [Equiv.permCongr_apply]
  exact fun h => hσ (e.symm w) (e.injective (h.trans (e.apply_symm_apply w).symm))

theorem sum_relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (L R : ℕ) (e : V ≃ W) (F : (W → Site) → ℝ) :
    ∑ x ∈ tables L R V, F (x ∘ e.symm) = ∑ y ∈ tables L R W, F y := by
  refine sum_equiv (e.arrowCongr (Equiv.refl Site)) (fun x => ?_) (fun _ _ => rfl)
  simp only [tables, Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply]
  exact e.symm.surjective.forall

theorem sum_relabel_crowded [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (κ : ℝ) (L R : ℕ) (e : V ≃ W) (F : (W → Site) → ℝ) :
    ∑ x ∈ tables L R V with Crowded κ R x, F (x ∘ e.symm) =
      ∑ y ∈ tables L R W with Crowded κ R y, F y := by
  rw [sum_filter, sum_filter, ← sum_relabel L R e]
  exact sum_congr rfl fun x _ => by rw [crowded_comp]

theorem sum_load_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n → Site)) {w : (Fin n → Site) → ℝ}
    (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ∑ x ∈ T, w x * (Circle.load h i j k x σ / double i j ν R ^ n) ≤
        (∑ x ∈ T, w x * density h i j R x σ) + ε := by
  let d := ε / (T.card + 1)
  have hd : 0 < d := by unfold d; positivity
  have h1 : ∀ᶠ k in atTop, ∀ x ∈ T, Circle.load h i j k x σ / double i j ν R ^ n <
      density h i j R x σ + d := (Finset.eventually_all _).mpr fun x _ =>
    load_eventually h hij R x σ hd
  filter_upwards [h1] with k hk
  refine le_trans (b := ∑ x ∈ T, (w x * density h i j R x σ + d)) (sum_le_sum fun x hx => ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (hk x hx).le (hw x hx).1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hd.le (hw x hx).2)
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    unfold d
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
