module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Compare

/-!
# Scoring each candidate under the full posterior

Ordinary blocks use just their incident reports. A fixed collection of
exceptional centers is assigned the maximal score. Centers outside the
exploration domain have zero score.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable (c : Site) (L : ℕ) (V₀ bad : Finset Site)
    {I K : Type} [Fintype I] [Fintype K]
    (S : I × Fin 2 → Observable) (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ)
    (T : Site → K × Fin 2 → Observable) (hT : ∀ v i, Measurable (T v i))
    (z : Site → K × Fin 2 → ℝ)

def costAt (v : Site) : Observable :=
  if v ∈ V₀ then
    if v ∈ bad then fun _ => 1 else mark c L (T v) (hT v) (z v) v
  else 0

theorem costAt_test (v : Site) : Test (costAt c L V₀ bad T hT z v) 1 := by
  unfold costAt
  split
  · split
    · exact ⟨measurable_const,fun _ => by norm_num⟩
    · exact mark_test ..
  · exact ⟨measurable_const,fun _ => by simp⟩

theorem costAt_range (v : Site) (σ : SpinConfiguration 2) :
    costAt c L V₀ bad T hT z v σ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold costAt
  split
  · split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact mark_range ..
  · exact ⟨le_rfl,zero_le_one⟩

theorem costAt_support (hl : ∀ v ∈ V₀, v ∉ bad → ∀ i, Local L (T v i)) (v : Site) :
    DependsOn (costAt c L V₀ bad T hT z v) (ball c L v 4 : Set Site) := by
  unfold costAt
  by_cases hv : v ∈ V₀
  · rw [ite_eq_left hv]
    split
    · exact fun _ _ _ => rfl
    · exact mark_depends _ _ _ _ _ _ (hl v hv ‹_›)
  · rw [ite_eq_right hv]
    exact fun _ _ _ => rfl

def score (hl : ∀ v ∈ V₀, v ∉ bad → ∀ i, Local L (T v i))
    (h : ∀ v ∈ V₀, v ∉ bad → Same c L S hS y v (T v) (hT v) (z v)) :
    Probe.Score (spins c L) V₀ (conditional c L S hS y) where
  score := costAt c L V₀ bad T hT z
  managed := costAt_test c L V₀ bad T hT z
  positive v σ := (costAt_range c L V₀ bad T hT z v σ).1
  known v σ τ he := by
    refine costAt_support c L V₀ bad T hT z hl v ?_
    intro x hx
    have ht := (mem_move_box ..).mp (mem_ball.mp hx)
    exact he _ (by simpa using ht) x (index_mem c L x)
  probe := by
    intro v V σ τ hv hv' he g D hg hd
    rw [costAt,ite_eq_left hv]
    by_cases hb : v ∈ bad
    · rw [ite_eq_left hb]
      have hs (x) := abs_le.mp (hg.mean (conditional c L S hS y V x).toMeasure)
      simp only [integral_const,probReal_univ,one_smul]
      linarith [(hs σ).2,(hs τ).1,(abs_nonneg _).trans (hg.2 τ)]
    · rw [ite_eq_right hb]
      exact (h v hv hb).probe hv' he hg hd

theorem measurable_costAt {U : Type} [MeasurableSpace U]
    {T : U → Site → K × Fin 2 → Observable} (hT : ∀ u v i, Measurable (T u v i))
    (hm : ∀ v i, Measurable fun p : U × SpinConfiguration 2 => T p.1 v i p.2)
    {Z : U → Site → K × Fin 2 → ℝ} (hZ : ∀ v, Measurable fun u => Z u v)
    {σ : U → SpinConfiguration 2} (hσ : Measurable σ) (v : Site) :
    Measurable fun u => costAt c L V₀ bad (T u) (hT u) (Z u) v (σ u) := by
  unfold costAt
  by_cases hv : v ∈ V₀
  · by_cases hb : v ∈ bad
    · simp only [ite_eq_left hv,ite_eq_left hb]
      exact measurable_const
    · simp only [ite_eq_left hv,ite_eq_right hb]
      exact measurable_mark c L v (R := fun u => T u v) (fun u => hT u v)
        (hm v) (hZ v) hσ
  · simp only [ite_eq_right hv]
    exact measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
