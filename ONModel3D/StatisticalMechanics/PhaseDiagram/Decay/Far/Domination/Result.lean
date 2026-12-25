module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Lattice
import Mathlib.Tactic

/-! Two far legs of equal sign against a bounded observable of a box, arrival/project.md (3)
and (4) with the frames, in a boundary state with at least three components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter MeasureTheory Domination
open Duration (Window tendsto_observe)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- A bounded observable of a box which is small where a traceless reading is small pairs
with two far legs like the squares of their predictions. -/
theorem domination (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Domination i j ν := by
  obtain ⟨k, hk⟩ : ∃ k : Fin N, k ∉ ({i, j} : Finset (Fin N)) := by
    by_contra! hn
    have h1 := Finset.card_le_card fun k (_ : k ∈ Finset.univ) => hn k
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := h1.trans (Finset.card_insert_le i {j})
    rw [Finset.card_singleton] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hf := axis_frame hij (Ne.symm hk.1) (Ne.symm hk.2)
  refine ⟨480, by norm_num, fun r c g w w' θ hc hg hgr hw hw' hwr hwr' hle hθ => ?_⟩
  have hle' (σ : SpinConfiguration N) : |g σ| ≤ 2 * view (box r) c (pole i) (pole j) σ := by
    have h1 := hle σ
    rw [show EuclideanSpace.single i 1 = pole i from rfl,
      show EuclideanSpace.single j 1 = pole j from rfl, quad_diff] at h1
    exact h1.trans (min_le_small _)
  let s (σ : SpinConfiguration N) : ℝ := scene r c i j k (look r σ)
  have hG (w : Window) (hwr : ∀ x ∈ w.support, x ∉ box r) (l : Fin N) :=
    tendsto_guess h hwr (e := pole l) (by simp [pole]) (continuous_scene (r := r) (c := c) (i := i)
      (j := j) (k := k))
  have hF : Continuous fun σ : SpinConfiguration N => g σ * far i j w w' σ := by
    simp only [far_eq]
    exact hg.fun_mul (((continuous_signal _ _).fun_mul (continuous_signal _ _)).fun_sub
      ((continuous_signal _ _).fun_mul (continuous_signal _ _)))
  have h1 := le_of_tendsto_of_tendsto (tendsto_observe h hF).abs
    (((((hG w hwr i).add (hG w hwr j)).add (hG w' hwr' i)).add (hG w' hwr' j)).const_mul 24)
    ((eventually_injOn_dyadic (box r ∪ (w.support ∪ w'.support))).mono fun n hn =>
      torus_le h.pos.le hij (Ne.symm hk.1) (Ne.symm hk.2) hn hg hgr hw hw' hwr hwr' hle')
  simp only [← predict_eq] at h1
  have hM (w : Window) (l : Fin N) : Integrable (fun σ => predict ν r w l σ ^ 2) ν.toMeasure := by
    rw [predict_eq]
    exact (((continuous_signal w (pole l)).memLp_of_hasCompactSupport
      (.of_compactSpace _)).condExp one_le_two).integrable_sq
  have hV (u v : SpinSpace N) {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
      Integrable (fun σ => view (box r) c u v σ * F σ) ν.toMeasure :=
    hF.bdd_mul (c := 1) (continuous_lattice (box r) c u v).aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, view, abs_of_nonneg (small_nonneg _)]
      exact (small_le _).trans (min_le_left _ _))
  have key (l : Fin N) : ∫ σ, s σ * predict ν r w l σ ^ 2 ∂ν.toMeasure +
      ∫ σ, s σ * predict ν r w' l σ ^ 2 ∂ν.toMeasure ≤ 10 * θ := by
    have hP := (hM w l).fun_add (hM w' l)
    have hs {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
        Integrable (fun σ => s σ * F σ) ν.toMeasure ∧ ∫ σ, s σ * F σ ∂ν.toMeasure =
          ∫ σ, view (box r) c (pole i) (pole j) σ * F σ ∂ν.toMeasure +
          ∫ σ, view (box r) c (pole i) (pole k) σ * F σ ∂ν.toMeasure +
          ∫ σ, view (box r) c (pole j) (pole k) σ * F σ ∂ν.toMeasure +
          ∫ σ, view (box r) c (half (pole i) (pole j)) (pole k) σ * F σ ∂ν.toMeasure +
          ∫ σ, view (box r) c (half (pole i) (-pole j)) (pole k) σ * F σ ∂ν.toMeasure := by
      have e : (fun σ => s σ * F σ) = fun σ => view (box r) c (pole i) (pole j) σ * F σ +
          view (box r) c (pole i) (pole k) σ * F σ + view (box r) c (pole j) (pole k) σ * F σ +
          view (box r) c (half (pole i) (pole j)) (pole k) σ * F σ +
          view (box r) c (half (pole i) (-pole j)) (pole k) σ * F σ := by
        funext σ
        simp only [s, scene_look, sight]
        ring
      have i1 := (hV (pole i) (pole j) hF).fun_add (hV (pole i) (pole k) hF)
      have i2 := i1.fun_add (hV (pole j) (pole k) hF)
      have i3 := i2.fun_add (hV (half (pole i) (pole j)) (pole k) hF)
      have i4 := hV (half (pole i) (-pole j)) (pole k) hF
      rw [e, integral_add i3 i4, integral_add i2 (hV (half (pole i) (pole j)) (pole k) hF),
        integral_add i1 (hV (pole j) (pole k) hF),
        integral_add (hV (pole i) (pole j) hF) (hV (pole i) (pole k) hF)]
      exact ⟨i3.fun_add i4, rfl⟩
    rw [← integral_add (hs (hM w l)).1 (hs (hM w' l)).1]
    simp only [← mul_add]
    rw [(hs hP).2]
    have n2 : ‖-pole j‖ = 1 := by rw [norm_neg, hf.second]
    have o1 : ⟪pole i, -pole j⟫_ℝ = 0 := by rw [inner_neg_right, hf.plane, neg_zero]
    have o2 : ⟪-pole j, pole k⟫_ℝ = 0 := by rw [inner_neg_left, hf.right, neg_zero]
    linarith [integral_view_le hc hθ hf.first hf.second hf.plane l,
      integral_view_le hc hθ hf.first hf.third hf.left l,
      integral_view_le hc hθ hf.second hf.third hf.right l,
      integral_view_le hc hθ (norm_half hf.first hf.second hf.plane) hf.third
        (half_inner hf.left hf.right) l,
      integral_view_le hc hθ (norm_half hf.first n2 o1) hf.third (half_inner hf.left o2) l]
  have k1 := key i
  have k2 := key j
  refine h1.trans ?_
  simp only [s] at k1 k2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
