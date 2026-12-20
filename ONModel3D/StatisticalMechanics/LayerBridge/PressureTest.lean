module

public import ONModel3D.StatisticalMechanics.LayerBridge.Comparison
public import ONModel3D.StatisticalMechanics.LayerBridge.Single
import Mathlib.Tactic.Linarith

/-! Finite-section cost of one translated family of antisymmetric
insertions in ising-ii/lateral.md, lines 57–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

open Lateral

variable {μ : ProbabilityMeasure (SpinConfiguration N)} {L : ℕ} {S J : Finset Site}

def readingError (β : ℝ) (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N))
    (a d : C(Pattern N S,ℝ)) (t : ℝ) : ℝ :=
  t * (∫ σ, probe β k a d σ ∂μ.toMeasure) - (penalty β a d + 2*‖probe β k a d‖^2) * t^2

theorem pressure_test (hL : D.B = face D.k L) (hg : IsGibbsState D.β μ)
    (ht : ∀ x : Site, x D.k = 0 → translate x μ = μ)
    (hJ : ∀ x ∈ J, x D.k = 0) (hw : ∀ x ∈ J, move x S ⊆ D.B)
    (hd : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (move x S) (move y S))
    (a d : C(Pattern N S,ℝ)) {t : ℝ} (he : |t| ≤ 1 / (2*‖probe D.β D.k a d‖+1))
    (s : ℤ) (m r : ℕ) (hs : s ≤ 0) (hm : 0 < s + m) :
    (J.card:ℝ) * readingError D.β D.k μ a d t ≤ rimFactor D.β r m * rim D.k L +
      endpointMean D hβ r (translate (Pi.single D.k (s-r-1)) μ) +
      endpointMean D hβ r (translate (Pi.single D.k (s+m+r+1)) μ) := by
  obtain ⟨U,c,hc,hf,hv⟩ := single_array hβ D.flat hJ hw hd a d t s m hs hm
  have hx := log_product_le D hβ hL hg U c s m r hc (by rw [hf]; exact factors_pos _ _ he)
  rw [hf,hv] at hx
  have hl := (factors_log_lower (probe D.β D.k a d) J hJ ht he).trans hx
  unfold readingError
  linarith only [hl]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
