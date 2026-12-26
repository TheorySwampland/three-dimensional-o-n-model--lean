module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Definition

/-! If a property holds eventually along every moving lift of a point,
it holds on a fixed physical neighborhood at all sufficiently fine
meshes. A failure would give a sequence of shrinking counterexamples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial
open scoped Topology

variable {ι : Type} {X : ι → Point 2}

theorem uniform_of_lift {P : ℕ → (ι → Site) → Prop}
    (h : ∀ {v : ℕ → ℕ}, Tendsto v atTop atTop → ∀ {x : ℕ → ι → Site},
      Lift atTop v x X → ∀ᶠ j in atTop, P (v j) (x j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) → P k x := by
  by_contra hn
  have hbad (j : ℕ) : ∃ k ≥ j, ∃ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ Spatial.unit j) ∧ ¬P k x := by
    by_contra! hgood
    exact hn ⟨Spatial.unit j, unit_pos j, eventually_atTop.mpr ⟨j, hgood⟩⟩
  choose v hv x hx hfail using hbad
  have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  have hl : Lift atTop v x X := by
    intro i
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => hx j i) (unit_zero tendsto_id))
  obtain ⟨j, hj⟩ := (h ht hl).exists
  exact hfail j hj

theorem index_near [Finite ι] (X : ι → Point 2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ i, dist (point k ((index k ∘ X) i)) (X i) ≤ δ :=
  eventually_all.mpr fun i => (Metric.tendsto_nhds.mp (lift_index tendsto_id X i) δ hδ).mono
    fun _ h => h.le

theorem uniform_gap [Finite ι] (hi : Function.Injective X) :
    ∃ δ t : ℝ, 0 < δ ∧ 0 < t ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) → Scale.Gap x (t * (2 : ℝ)^k) := by
  obtain ⟨t, ht, hc⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((clear_small hi).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ, hδ, hg⟩ := uniform_of_lift (X := X)
    (P := fun k x => Scale.Gap x (t * (2 : ℝ)^k)) (fun {_} _ {_} hx => hx.gap hc)
  exact ⟨δ, t, hδ, ht, hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
