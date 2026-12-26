module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Window
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Cluster
import Mathlib.Tactic

/-! The first positive singlet cluster follows from exact window counts at the trivial type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ ε : ℝ} {lead : ℕ+ → ℝ}

theorem below {r : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (hr : 0 < r) (f : Wave N L) (hf : f ≠ 0)
    (hinv : ∀ g s t, Rotates g s t → f t = f s) (he : IsEigenfunction β r f)
    (hI :
      let W := singlets β r N L none
        {E : ℝ | L.val * E ∈ Set.Ioo (-ε) (4 * Real.pi - ε / 2)}
      Module.Finite ℂ W ∧ Module.finrank ℂ W = 1) :
    singlets β r N L none {E : ℝ | 0 < E ∧ L.val * E ≤ 4 * Real.pi - ε} = ⊥ := by
  refine no_positive ?_ ?_ (fun _ h => h.1) hr f hf hinv he hI
  · simp only [Set.mem_ofPred_eq, Set.mem_Ioo, mul_zero]
    constructor <;> linarith
  · rintro E ⟨hE, h⟩
    have hp : 0 < (L.val : ℝ) * E := mul_pos (by exact_mod_cast L.pos) hE
    exact ⟨by linarith, by linarith⟩

theorem cluster_of_invariant (hN : 2 ≤ N.val)
    (hv : ∀ᶠ L : ℕ+ in atTop, Even L.val → 0 < lead L ∧
      ∃ f : Wave N L, f ≠ 0 ∧ (∀ g s t, Rotates g s t → f t = f s) ∧
        IsEigenfunction β (lead L) f)
    (hc : ∀ u v : ℝ, u < v → u ∉ Set.range frequency → v ∉ Set.range frequency →
      Uniformly N 1 (fun L _ R c p => WindowCount β ρ (lead L) c L R p u v)) :
    FirstSingletCluster N β lead := by
  unfold FirstSingletCluster
  filter_upwards [Energy.windows (multiplicity (action N)) (multiplicity_zero N)
    (multiplicity_one N) (multiplicity_two hN)] with ε hw
  obtain ⟨hε, hπ, ha, hb, hc₀, hd, h₁, h₁₀, h₂⟩ := hw
  have hm := hc (-ε) (4 * Real.pi - ε / 2) (by linarith) ha hb
  have hp := hc (4 * Real.pi - ε) (4 * Real.pi + ε) (by linarith) hc₀ hd
  filter_upwards [hv, window admissible_none hm h₁, window admissible_none hp h₁₀,
    window admissible_zero hp h₂] with L h0 hm' hp' hz hL
  obtain ⟨hr, f, hf, hinv, he⟩ := h0 hL
  rw [central_interval]
  exact ⟨below hε hπ hr f hf hinv he (hm' hL), (hp' hL).1, (hp' hL).2, hz hL⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
