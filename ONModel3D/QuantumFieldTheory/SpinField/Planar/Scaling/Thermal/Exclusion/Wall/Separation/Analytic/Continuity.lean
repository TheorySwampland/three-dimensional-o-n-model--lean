module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Second

/-! The same lattice estimate gives continuity in the position of
a fresh stress. A first-difference bound suffices, with no need to
identify the limiting derivative in this variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {E ι : Type*} [TopologicalSpace E] {l : Filter ι} {N : ι → ℝ}
    {f : E → ι → ℝ} {F : E → ℝ} {y : E}

def Spatial (l : Filter ι) (N : ι → ℝ) (f : E → ι → ℝ) (y : E) : Prop :=
  ∃ (X : ι → (Fin 3 → ℤ) → ℝ) (p : E → ι → Fin 3 → ℤ) (a : E → Fin 3 → ℝ) (D : ℝ),
    0 ≤ D ∧ (∀ i, ContinuousAt (fun z => a z i) y) ∧
    ∀ᶠ z in 𝓝 y,
      (∀ i, Tendsto (fun j => (p z j i:ℝ)/N j) l (𝓝 (a z i))) ∧
      Tendsto (fun j => X j (p z j) - f z j) l (𝓝 0) ∧
      ∀ᶠ j in l, ∀ b : Fin 3 → ℤ, (∀ i, b i ∈ Set.uIcc (p y j i) (p z j i)) →
        ∀ i, |step (N j) (X j) i b| ≤ D

theorem Spatial.continuous [l.NeBot] (h : Spatial l N f y) (hn : Tendsto N l atTop)
    (hf : ∀ᶠ z in 𝓝 y, Tendsto (f z) l (𝓝 (F z))) :
    ContinuousAt F y := by
  obtain ⟨X,p,a,D,hD,ha,hx⟩ := h
  have hu : ∀ᶠ z in 𝓝 y, Tendsto (fun j => X j (p z j)) l (𝓝 (F z)) := by
    filter_upwards [hx,hf] with z hz hg
    simpa only [sub_add_cancel,zero_add] using hz.2.1.add hg
  let g (z : E) := ∑ i, |a z i - a y i| * D
  have hg : ContinuousAt g y := by
    exact tendsto_finsetSum _ fun i _ => ((ha i).tendsto.sub_const _).abs.mul_const _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hx,hu,hg.eventually_lt_const (by simpa [g] using hε)]
    with z hz h₁ h₂
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ h₂
  have hp : Tendsto (fun j => ∑ i, |(p z j i:ℝ)/N j - (p y j i:ℝ)/N j| * D)
      l (𝓝 (g z)) :=
    tendsto_finsetSum _ fun i _ => ((hz.1 i).sub (hx.self_of_nhds.1 i)).abs.mul_const _
  refine le_of_tendsto_of_tendsto (h₁.sub hu.self_of_nhds).abs hp ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hz.2.2] with j hj hs
  exact variation hj hD hs (fun _ => Set.right_mem_uIcc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
