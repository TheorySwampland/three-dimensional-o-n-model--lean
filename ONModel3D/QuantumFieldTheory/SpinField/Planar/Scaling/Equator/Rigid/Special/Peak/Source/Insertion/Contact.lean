module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Variation
import Mathlib.Tactic.Positivity

/-! A moving lattice site may approach the second insertion along any
filter. Uniform bounds for the density and a single plateau suffice
for passage to the limiting spherical contact estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord smooth_weight)
open Equator.Quiet.Sphere renaming weight → density
open scoped ContDiff

variable {ι : Type*} {l : Filter ι} [l.NeBot] {H : ι → Chart}
    {F : PairField} {d ε T C : ℝ} {z : Point 2}

theorem contact_limit (hε : 0 < ε) (hC : 0 ≤ C) (hz : ε < chord 0 z)
    (hp : Tendsto (fun i => (H i).center) l (𝓝 z))
    (hr : ∀ᶠ i in l, (H i).Regular ∧ (H i).Estimate ε C)
    {b : Point 2 → ℝ} (hb : ContDiff ℝ 1 b) (hB : ∃ B, ∀ q, |b q| ≤ B) (h₀ : b 0 = 0)
    (hv : Tendsto (fun i => (H i).value b) l (𝓝 (Cap.slope F d T z b))) :
    |Cap.slope F d T z b| ≤ density 3 z * (C * loss ε * cost z b) := by
  obtain ⟨B, hB⟩ := hB
  have h₁ := ((smooth_chord 0).continuous.tendsto z).comp hp
  have h₂ := ((smooth_weight 3).continuous.tendsto z).comp hp
  have h₃ := ((continuous_cost hb hB h₀).tendsto z).comp hp
  refine le_of_tendsto_of_tendsto hv.abs (h₂.mul (h₃.const_mul (C * loss ε))) ?_
  filter_upwards [hr, h₁.eventually (Ioi_mem_nhds hz)] with i hi hz'
  exact hi.2.contact hi.1 hε hC (le_of_lt hz') hb ⟨B, hB⟩ h₀

/-- A normalized family of two-hole observations at each separated
pair. The regularity and contact prices are local uniformly in the
second insertion, while the convergence is pointwise in its limit. -/
structure Readings (l : Filter ι) (F : PairField) (d : ℝ) : Prop where
  point : ∀ T > 0, ∀ ε > 0, ∃ C ≥ 0, ∀ z : Point 2, ε < chord 0 z →
    ∃ H : ι → Chart, Tendsto (fun i => (H i).center) l (𝓝 z) ∧
      (∀ᶠ i in l, (H i).Regular ∧ (H i).Estimate ε C) ∧
      ∀ b : Point 2 → ℝ, ContDiff ℝ ∞ b → (∃ B : ℝ, ∀ q, |b q| ≤ B) → b 0 = 0 →
        Tendsto (fun i => (H i).value b) l (𝓝 (Cap.slope F d T z b))

theorem Readings.variation (h : Readings l F d)
    (hd : ∀ T > 0, ∀ ρ > 0, ∀ n : ℝ, ∀ z ≠ 0, DifferentiableAt ℝ
      (surface F d T z (Cap.direction ρ z) (localized n ρ z)) 0)
    (hm : ∀ T > 0, ∀ ρ > 0, ∀ n t : ℝ,
      Measurable (fun z => Cap.profile F d T z (localized n ρ z) t)) : Variation F d := by
  refine ⟨hd, hm, ?_⟩
  intro T hT ε hε
  have hδ := half_pos hε
  obtain ⟨C, hC, hc⟩ := h.point T hT _ hδ
  refine ⟨C * loss (ε/2), mul_nonneg hC (zero_le_one.trans (loss_one hδ)), ?_⟩
  intro z hz b hb hB h₀ _
  have h₁ := (half_lt_self hε).trans_le hz
  obtain ⟨H, hp, hr, hv⟩ := hc z h₁
  exact contact_limit hδ hC h₁ hp hr (hb.of_le (by simp)) hB h₀ (hv b hb hB h₀)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
