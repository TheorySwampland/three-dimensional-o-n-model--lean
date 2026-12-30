module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Bound
import Mathlib.Tactic.Linarith

/-! Reduce every fixed rectangular pin plan to short transit in the
unpunctured belt, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Mesh

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Mesh

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset Filter
open NonGaussian (twoPoint)

open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Relative (clock)
open Ramp (Gap ball)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η σ ρ γ : ℝ}
    {c : Site} {R : ℕ} {D Λ : Finset Site}

theorem pinned (ht : Current.BoundedTwist)
    (hη : 0 < η) (hβ : 100*η ≤ ρ) (hβ' : 3*ρ ≤ 1) (hσ : 100*η ≤ σ/2)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k l : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β ν → ∀ {R i : ℕ} {D V Λ : Finset Site} {c : Site}
      (g : Ramp.Gap c R D) (T : Finset (Site × Site)), (R:ℝ) * Thermal.m β ≤ 1 → T.card ≤ l → (R:ℝ)/2^i = N →
      1/g.width ≤ N^γ → V ⊆ Ramp.Budget.Geometry.core g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) (Ramp.Budget.Geometry.padding R N ρ) →
      ((Ramp.Budget.Geometry.core g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) (Ramp.Budget.Geometry.padding R N ρ) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      move c (box (2*R)) ⊆ Λ →
      ∀ a b : ↥Λ, a.val ∈ Ramp.ball c R g.low → b.val ∉ Ramp.ball c R g.high →
        b.val ∈ move c (box (2*R)) →
        ∃ S : Set (List ↥Λ),
          (∑' u, S.indicator (NonGaussian.Bridge.ordinary (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) 1 a b) u) ≤
            ENNReal.ofReal (1/N^k) * ENNReal.ofReal (NonGaussian.twoPoint ν (b.val-a.val)) ∧
          ∀ u ∉ S, (∀ z ∈ u, z.val ∉ T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) →
            threshold ν (2^i) N η ≤ (Ramp.Budget.Geometry.visited (2^i) V u).card := by
  have hb : 0 < ρ := by linarith only [hη,hβ]
  have hs : 0 < σ := by linarith only [hη,hσ]
  have hu : min ρ (σ/2) ≤ 1 := (min_le_left ..).trans (by linarith only [hβ'])
  filter_upwards [Infrared.Panel.White.Bridge.Mesh.words ht hη (le_min hβ hσ) hu hγ hγ' k,
    Infrared.Panel.White.Bridge.Transit.uniform ht hη (by linarith only [hβ,hβ']) hγ' k,
    pin_volume hb hβ' hs l] with N hw ht hp
  intro β ν _ hν R i D V Λ c g T hmass hl hr hg hv he hΛ a b hx hy hY
  let τ : Length.Band := ⟨β,hν.band⟩
  have h := ht τ g hmass hr hg hΛ
  rw [hν.state]
  have hR : N ≤ (R:ℝ) := hr.symm.le.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  obtain ⟨f,hf,hf'⟩ := h a b hx hy hY
  let U := V ∪ (Ramp.Budget.Geometry.belt g ∩ T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect)
  have hm : U ⊆ Ramp.Budget.Geometry.belt g := union_subset (hv.trans (filter_subset _ _)) inter_subset_left
  have hd := hw τ (J := ∅) (w := 0) (V := U) (Λ := Λ) g hmass hr hg
  rw [core_empty] at hd
  have hsub : short ∅ (Ramp.Budget.Geometry.belt g) f (unit (StatisticalMechanics.PhaseDiagram.XY.freeState β) R/N^η) ⊆
      {h | (NonGaussian.Relative.clock f).spent (Ramp.Budget.Geometry.belt g) h < unit (StatisticalMechanics.PhaseDiagram.XY.freeState β) R/N^η} := fun _ hh => hh.2
  obtain ⟨S,h₁,h₂⟩ := hd hm (hp g T hl hR he) a b f hf hx hy hY
    ((measureReal_mono hsub).trans hf')
  refine ⟨S,h₁,fun u hu hj => ?_⟩
  have hc := h₂ u hu (by simp)
  unfold U at hc
  rwa [visited_pin g u hj] at hc

/-- The sampling gap may itself be strictly inside the test gap. -/
theorem crosses (ht : Current.BoundedTwist)
    (hη : 0 < η) (hβ : 100*η ≤ ρ) (hβ' : 3*ρ ≤ 1) (hσ : 100*η ≤ σ/2)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k l : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β ν → ∀ {R i : ℕ} {D J V Λ : Finset Site} {c : Site}
      (g : Ramp.Gap c R D) (G : Ramp.Gap c R J) (T : Finset (Site × Site)), (R:ℝ) * Thermal.m β ≤ 1 → T.card ≤ l →
      (R:ℝ)/2^i = N → 1/g.width ≤ N^γ → G.low ≤ g.low → g.high ≤ G.high →
      V ⊆ Ramp.Budget.Geometry.core g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) (Ramp.Budget.Geometry.padding R N ρ) →
      ((Ramp.Budget.Geometry.core g (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) (Ramp.Budget.Geometry.padding R N ρ) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      move c (box (2*R)) ⊆ Λ →
      Ramp.Budget.Geometry.Crosses β ν G (T.biUnion Stress.Fixed.Construction.Displacement.Report.Layer.rect) V Λ (2^i) (threshold ν (2^i) N η) (1/N^k) := by
  filter_upwards [pinned ht hη hβ hβ' hσ hγ hγ' k l] with N h
  intro β ν _ hν R i D J V Λ c g G T hmass hl hr hg ha hb hv he ht a b hx hy
  exact h β ν hν g T hmass hl hr hg hv he ht a b
    (Ramp.ball_mono ha (mem_sdiff.mp hx).1)
    (fun hz => (mem_sdiff.mp hy).2 (Ramp.ball_mono hb hz)) (band_cover G.right hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Mesh
end
