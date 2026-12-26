module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Feature
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-! Descent for the one-site chessboard estimate in `centerstep/repeat.md`.
Each vertex puts the same label on all its incident half-edges. This condition is
preserved by both reflections, so the edge descent also gives a constant vertex table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open MeasureTheory PhaseDiagram Moderate.Domination

variable {V E B X Ω : Type} {site : E × Bool → V} {k : ℕ}

open Classical in
private def copy (M : Mirror site) (u : V → B) (v : V) : B :=
  if M.lower v then u v else u (M.flip v)

private theorem low_copy (M : Mirror site) (u : V → B) :
    M.low (u ∘ site) = copy M u ∘ site := by
  funext d
  simp only [Mirror.low, Function.comp_apply, M.site_dart, copy]

private theorem low_copy_flip (M : Mirror site) (u : V → B) :
    M.low ((u ∘ site) ∘ M.dart) = copy M (u ∘ M.flip) ∘ site := by
  rw [show (u ∘ site) ∘ M.dart = (u ∘ M.flip) ∘ site from
    funext fun d => congrArg u (M.site_dart d), low_copy]

variable [Fintype V] [Fintype E] [Finite B]
  [MeasurableSpace X] [MeasurableSpace Ω]
  {γ : Measure Ω} [IsProbabilityMeasure γ] {φ : B → X → Ω → ℝ} {D : Ω → ℝ}

/-- Among the maximizing vertex tables there is one that agrees across every edge. -/
theorem exists_agree (hφ : Enveloped γ φ D) (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ e, ∃ M : Mirror site, ¬ (M.lower (site (e, false)) ↔ M.lower (site (e, true))))
    (u : V → B) : ∃ v : V → B, (∀ e, v (site (e, false)) = v (site (e, true))) ∧
      total γ φ (fun _ => 1) site μ (u ∘ site) ≤
        total γ φ (fun _ => 1) site μ (v ∘ site) := by
  classical
  have := Fintype.ofFinite B
  let P (v : V → B) := total γ φ (fun _ => 1) site μ (v ∘ site)
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Finset.univ P ⟨u, Finset.mem_univ u⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun v => P v = P m)
    (fun v => skew (v ∘ site)) ⟨m, by simp⟩
  have hv : P v = P m := (Finset.mem_filter.mp hv).2
  refine ⟨v, fun e => ?_, (hmax u (Finset.mem_univ u)).trans_eq hv.symm⟩
  by_contra he
  obtain ⟨M, hM⟩ := hm e
  have h := M.two_total_le μ hφ (measurable_const (a := (1 : ℝ))) le_rfl
    (fun _ => (abs_one : |(1 : ℝ)| = 1).le) (v ∘ site)
  have hlt := M.skew_lt (v ∘ site) hM he
  rw [low_copy, low_copy_flip] at h hlt
  change 2 * P v ≤ P (copy M v) + P (copy M (v ∘ M.flip)) at h
  have ha := hmax (copy M v) (Finset.mem_univ _)
  have hb := hmax (copy M (v ∘ M.flip)) (Finset.mem_univ _)
  have h₁ := hmin (copy M v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have h₂ := hmin (copy M (v ∘ M.flip)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  omega

/-- On the dyadic torus the maximizing table can be chosen constant. -/
theorem exists_constant (hφ : Enveloped γ φ D) (μ : Measure X) [IsProbabilityMeasure μ]
    (u : DyadicTorus k → B) : ∃ b : B,
      total γ φ (fun _ => 1) (ends k) μ (u ∘ ends k) ≤
        total γ φ (fun _ => 1) (ends k) μ (fun _ => b) := by
  obtain ⟨v, hv, he⟩ := exists_agree hφ μ exists_mirror u
  have hstep (x : Site) (i : Fin 3) :
      (v ∘ dyadicProjection k) (x + Pi.single i 1) = (v ∘ dyadicProjection k) x := by
    rw [Function.comp_apply, map_add]
    exact (hv (dyadicProjection k x, i)).symm
  have hc (x : DyadicTorus k) : v x = v 0 := by
    let y : Site := fun i => (x i).val
    have hy : dyadicProjection k y = x := by
      funext i
      simp [dyadicProjection, y]
    simpa only [Function.comp_apply, hy, map_zero] using
      constant_of_add_step (v ∘ dyadicProjection k) hstep y
  exact ⟨v 0, he.trans_eq (congrArg _ (funext fun d => hc (ends k d)))⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
