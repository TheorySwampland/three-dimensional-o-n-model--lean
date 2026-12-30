module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed constants for arbitrary sequences of finite transfers and their stationary limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Filter Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V]
    {B k₀ : ℕ} {K₀ C c c₀ : ℝ}

/-- Select the constants before choosing any of the laws or potentials. -/
theorem uniform (M' M C₀ L₀ C₁ L₁ : ℕ) (hb : 3 ≤ B) (k₀ : ℕ)
    (hK : 0 ≤ K₀) (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hc : 0 < c) :
    ∃ C₂ L₂ : ℕ, ∃ K : ℝ, ∃ k : ℕ, ∃ d > (0:ℝ),
      ∀ (p : Letters U) (F : ∀ s, Word U s → ℝ)
        (q : ℕ → Letters V) (G : ℕ → ∀ s, Word V s → ℝ),
      Whole p F M' C₀ L₀ K₀ k₀ c₀ →
      Transfer p F (q 0) (G 0) 1 M' M C₁ L₁ C c →
      (∀ j : ℕ, Transfer (q j) (G j) (q (j+1)) (G (j+1)) B M M C₁ L₁ C c) →
      ∀ j : ℕ, Whole (q j) (G j) M C₂ L₂ K k d := by
  let k := max 9 k₀
  let d := min (c₀/5) c
  have hd : 0 < d := lt_min (by positivity) hc
  have hd₀ : 5*d ≤ c₀ := by linarith only [show d ≤ c₀/5 from min_le_left _ _]
  obtain ⟨D,hD⟩ := choose_increment B k hd
  let K := max (2*K₀*2^k+C) (2*C)
  let L₂ := max (max 16 L₁) (max (5*L₀) (20*D))
  refine ⟨max C₀ C₁,L₂,K,k,d,hd,?_⟩
  intro p F q G h₀ h₁ hs j
  induction j with
  | zero =>
    exact h₁.first h₀ hK hC (le_max_left _ _) (le_max_right _ _) hd (min_le_right _ _) hd₀
      (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
      (by unfold L₂; omega) (by unfold L₂; omega) (by unfold L₂; omega)
  | succ j ih =>
    exact (hs j).next ih hb hC (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
      (le_max_right _ _) (by unfold L₂; omega) (by unfold L₂; omega) hD

/-- The terminal one-sided estimate uses the same constants for all laws
obtained from this class of finite trials. -/
theorem uniform_profile [MeasurableSingletonClass V] (M' C₀ L₀ C₁ L₁ : ℕ) {M : ℕ}
    (hM : 3 ≤ M) (hb : 3 ≤ B) (k₀ : ℕ)
    (hK : 0 ≤ K₀) (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hc : 0 < c) :
    ∃ K > (0:ℝ), ∃ k : ℕ, ∃ d > (0:ℝ),
      ∀ (p : Letters U) (F : ∀ s, Word U s → ℝ)
        (q : ℕ → Letters V) (G : ℕ → ∀ s, Word V s → ℝ)
        (v : Letters V) (f : ∀ s, Word V s → ℝ),
      Whole p F M' C₀ L₀ K₀ k₀ c₀ →
      Transfer p F (q 0) (G 0) 1 M' M C₁ L₁ C c →
      (∀ j : ℕ, Transfer (q j) (G j) (q (j+1)) (G (j+1)) B M M C₁ L₁ C c) →
      Words atTop q v → (∀ S x, 0 < entries v S x) →
      (∀ s y, Tendsto (fun j => G j s y) atTop (𝓝 (f s y))) →
      (∀ j, Homogeneous (q j)) → (∀ j S x, 0 < entries (q j) S x) →
      Profile v f K k d := by
  obtain ⟨C₂,L₂,K,k,d,hd,hw⟩ := uniform (U := U) (V := V) M' M C₀ L₀ C₁ L₁ hb k₀ hK hC hc₀ hc
  refine ⟨allowance M C₂ K,allowance_pos _ _ _,k,d/2,by positivity,?_⟩
  intro p F q G v f h₀ h₁ hs hq hv hf hh hp
  exact profile_limit hq hv hf (.of_forall hh) (.of_forall hp) hM
    (.of_forall (hw p F q G h₀ h₁ hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
