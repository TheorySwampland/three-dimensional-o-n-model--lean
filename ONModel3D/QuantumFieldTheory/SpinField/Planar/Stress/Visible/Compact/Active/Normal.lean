module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Definition

/-!
# Analytic extraction with the center pinned at zero

Take charts before fixing either the source or the stress. The analytic
limit can then be restricted to a fixed source and differentiated in
the spectator positions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff
open TopologicalSpace


variable {m : ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin (m+2) → Site) → ℝ}

/-- The value of the exterior derivative on a configuration whose first
point is the active stress. -/
def jet (H : Config 2 (m+1) → ℝ) (I : List (Fin m × Fin 3))
    (v : Config 2 (m+1)) : ℝ :=
  derivatives I (fun y => H (Fin.cons (v 0) y)) (Fin.tail v)

/-- The corresponding lattice test, including the local insertion at zero. -/
def test (b : Spacing) (F : (Fin (m+2) → Site) → ℝ)
    (I : List (Fin m × Fin 3)) (v : Config 2 (m+1)) : ℝ :=
  differences b I (fun w => F (Fin.cons 0 (Fin.cons (Stencil.site b (v 0)) w)))
    (Stencil.site b ∘ Fin.tail v)

theorem jet_nil (H : Config 2 (m+1) → ℝ) (v : Config 2 (m+1)) : jet H [] v = H v := by
  change H (Fin.cons (v 0) (Fin.tail v)) = H v
  rw [Fin.cons_self_tail]

theorem jet_eq {H : Config 2 (m+1) → ℝ} {v : Config 2 (m+1)}
    (h : AnalyticAt ℝ H v) (I : List (Fin m × Fin 3)) :
    jet H I v = derivatives (liftIndex I) H v := by
  have hh : AnalyticAt ℝ H (Fin.cons (v 0) (Fin.tail v)) := by rwa [Fin.cons_self_tail]
  rw [jet, derivatives_cons hh, Fin.cons_self_tail]

theorem test_eq (b : Spacing) (F : (Fin (m+2) → Site) → ℝ)
    (I : List (Fin m × Fin 3)) (v : Config 2 (m+1)) :
    test b F I v =
      differences b (liftIndex (liftIndex I)) F (Fin.cons 0 (Stencil.site b ∘ v)) := by
  rw [test, ← differences_cons]
  have he : Stencil.site b ∘ v =
      Fin.cons (Stencil.site b (v 0)) (Stencil.site b ∘ Fin.tail v) := by
    rw [← Fin.comp_cons, Fin.cons_self_tail]
  rw [he, ← differences_cons]

theorem normal (hf : HasCharts a F) (ha : Vanishing a) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (H : Config 2 (m+1) → ℝ),
      AnalyticOnNhd ℝ H (domain m) ∧
      ∀ (I : List (Fin m × Fin 3)) (u : ℕ → Config 2 (m+1)) (v : Config 2 (m+1)),
        v ∈ domain m → Tendsto u atTop (𝓝 v) →
          Tendsto (fun j => test (a (φ j)) (F (φ j)) I (u j)) atTop (𝓝 (jet H I v)) := by
  obtain ⟨φ,hφ,hc⟩ := dense_subsequence (d := fun _ : Unit => m+2)
    (F := fun _ => F) (fun _ => hf) ha
  have hd : OnDense (a ∘ φ) (F ∘ φ) := hc ()
  let H := pointLimit (a ∘ φ) (F ∘ φ)
  have hf' := reindex_charts hf hφ.tendsto_atTop
  have ha' := ha.comp hφ.tendsto_atTop
  have hg (v : Config 2 (m+1)) (hv : v ∈ domain m) : AnalyticAt ℝ H (withCenter v) :=
    hd.analytic hf' ha' hv
  have ht : AnalyticOnNhd ℝ (H ∘ withCenter) (domain m) :=
    fun v hv => (hg v hv).comp (withCenter_analytic v)
  refine ⟨φ, hφ, H ∘ withCenter, ht, ?_⟩
  intro I u v hv hu
  have hp : Tendsto (fun j => position (a (φ j)) ∘ Fin.cons 0 (Stencil.site (a (φ j)) ∘ u j))
      atTop (𝓝 (withCenter v)) := by
    have h₀ (b : Spacing) : position b 0 = 0 := by funext i; simp [position]
    simp only [Stencil.position_cons, h₀]
    exact (withCenter_analytic v).continuousAt.tendsto.comp (Stencil.tendsto_config ha' hu)
  have hh := hd.differences hf' ha' tendsto_id (liftIndex (liftIndex I))
    (fun j => Fin.cons 0 (Stencil.site (a (φ j)) ∘ u j)) _ hv hp
  rw [one_mul] at hh
  simp only [test_eq, jet_eq (ht v hv)]
  rw [show derivatives (liftIndex I) (H ∘ withCenter) v = _ from
    derivatives_cons (hg v hv) (liftIndex I)]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
