module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Profile

/-!
# Uniform convergence on separated compact sets

Every mixed derivative is continuous at injective configurations.
Selecting a convergent subsequence of bad representatives therefore
upgrades moving convergence to the compact estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff


namespace PointSource.Profile

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {V : PointSource n} {H : Family} {m : ℕ}

theorem continuousAt_derivatives (h : V.Profile ν z H) (l : Fin m → Fin 2)
    (I : List (Fin (m + 1) × Fin 3)) {y : Config 2 (m + 1)} (hy : Function.Injective y) :
    ContinuousAt (derivatives I (H m l)) y := by
  have hd : ContDiffOn ℝ ∞ (H m l) {x | Function.Injective x} :=
    fun _ hx => (h.analytic l hx).contDiffAt.contDiffWithinAt
  exact (contDiffOn_derivatives hd I).continuousOn.continuousAt
    ((isOpen_injective_config _).mem_nhds hy)

/-- The compact set may move the source as well as the spectators. -/
theorem uniform (h : V.Profile ν z H) (l : Fin m → Fin 2)
    (I : List (Fin (m + 1) × Fin 3)) {L : Set (Config 2 (m + 1))}
    (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : Fin (m + 1) → Site, position (mesh (n j)) ∘ x ∈ L →
      |differences (mesh (n j)) I (V.mixedWord ν z l j) x -
        derivatives I (H m l) (position (mesh (n j)) ∘ x)| < ε := by
  by_contra hbad
  obtain ⟨φ, hφ, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hbad)
  push Not at hbad
  choose x hmem herr using hbad
  obtain ⟨y, hyl, ψ, hψ, hx⟩ := hL.tendsto_subseq
    (x := fun k => position (mesh (n (φ k))) ∘ x k) hmem
  have hy := hi y hyl
  have ht := h.converges (hφ.comp hψ.tendsto_atTop) l I (x ∘ ψ) y hy hx
  rw [one_mul] at ht
  have he := ht.sub ((h.continuousAt_derivatives l I hy).tendsto.comp hx)
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  rw [Real.dist_eq, sub_self, sub_zero] at hk
  exact (herr (ψ k)).not_gt hk

end PointSource.Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
