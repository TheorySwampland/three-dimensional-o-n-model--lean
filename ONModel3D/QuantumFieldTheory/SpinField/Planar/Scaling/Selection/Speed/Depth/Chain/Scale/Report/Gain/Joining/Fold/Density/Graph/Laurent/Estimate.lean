module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded homogeneous uniqueness yields a uniform weighted estimate on both sides of the time origin. This also applies to a rectangular observation operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent

open Filter
open Exterior (Rated weight weight_pos)
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {σ : ι → ℤ} {A : ι → E →L[ℝ] V}
    {γ ρ R B C : ℝ} {Y : ℤ → E} {Z : ℤ → V}

theorem estimate [FiniteDimensional ℝ E] [CompleteSpace V]
    (σ : ι → ℤ) (A : ι → E →L[ℝ] V)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hs : Summable fun i => ‖A i‖ * (weight ρ (σ i))⁻¹)
    (hu : ∀ Y : ℤ → E, (∀ n, ‖Y n‖ ≤ 1) →
      (∀ n, HasSum (fun i => A i (Y (n+σ i))) 0) → ∀ n, Y n = 0) :
    ∃ C ≥ (1:ℝ), ∃ γ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ γ ∈ Set.Icc γ₀ 1, Bound σ A γ C := by
  by_contra! hn
  have bad (m : ℕ) :
      ∃ (r : ℝ) (u : ℤ → E), ρ ≤ r ∧ 1-1/((m:ℝ)+1) ≤ r ∧ r ≤ 1 ∧
        Rated r u 1 ∧ 1/2 ≤ ‖u 0‖ ∧ Rated r (applyLine σ A u) (1/((m:ℝ)+1)) := by
    let b := max ρ (1-1/((m:ℝ)+1))
    have hb : b ∈ Set.Ioo (0:ℝ) 1 := ⟨hρ.1.trans_le (le_max_left _ _),
      max_lt hρ.2 (sub_lt_self _ (by positivity))⟩
    obtain ⟨r,hr,ha⟩ := hn ((m:ℝ)+1) (by simp) b hb
    obtain ⟨u,h₁,h₂,h₃⟩ := rescale (by positivity) (hb.1.trans_le hr.1) hr.2 ha
    exact ⟨r,u,(le_max_left _ _).trans hr.1,(le_max_right _ _).trans hr.1,
      hr.2,h₁,h₂,h₃⟩
  choose r u h h₁ h₂ hy hp hz using bad
  have ht : Tendsto r atTop (𝓝 1) := by
    have hh : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hk := hh.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hk
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hk hh h₁ h₂
  obtain ⟨φ,Y,hφ,hY⟩ := subsequence hρ.1 h hy
  have hv := unit_bound (u := u ∘ φ) (ht.comp hφ.tendsto_atTop) (fun j => hy (φ j)) hY
  have he := residual hρ.1 h tendsto_one_div_add_atTop_nhds_zero_nat hz
  have hq := homogeneous (σ := σ) (A := A) (u := u ∘ φ) (r := r ∘ φ)
    hρ hs (fun j => h (φ j)) (fun j => hy (φ j)) hY
    (fun n => (he n).comp hφ.tendsto_atTop)
  have hl : 1/2 ≤ ‖Y 0‖ :=
    ge_of_tendsto (hY 0).norm (.of_forall fun j => hp (φ j))
  rw [hu Y hv hq 0,norm_zero] at hl
  norm_num at hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent
end
