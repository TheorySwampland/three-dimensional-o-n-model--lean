module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Bound
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith

/-! For an exact record with a thin boundary, the unobserved part of
the belt has small volume. Sampling therefore meets typical bridges
uniformly throughout the mass window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory StatisticalMechanics Finset Filter
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Window.Bridge (band_cover)
open Equator.Window.Bridge.Mesh (threshold short unit core_empty visited_pin)
open Equator.Prior.Sheet (Thin pin_volume)
open Detect (Coupling Row coupling_pos)
open Detect.Window.Ramp.Budget.Plan (Grid grids)
open Detect.Window.Ramp.Shell (Origin)
open scoped ENNReal

variable {η σ ρ γ : ℝ}

theorem pinned (ht : Current.BoundedTwist)
    (hη : 0 < η) (hβ : 100*η ≤ ρ) (hβ' : 3*ρ ≤ 1) (hσ : 100*η ≤ σ/2)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
      Row β ν → ∀ {R i : ℕ} {D V Λ : Finset Site} {c : Site}
      (g : Gap c R D) (P : Finset Site), (R:ℝ) * Thermal.m β ≤ 1 → Thin P Q → (R:ℝ)/2^i = N →
      1/g.width ≤ N^γ → V ⊆ Geometry.core g P (Geometry.padding R N ρ) →
      ((Geometry.core g P (Geometry.padding R N ρ) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      move c (box (2*R)) ⊆ Λ →
      ∀ a b : ↥Λ, a.val ∈ ball c R g.low → b.val ∉ ball c R g.high →
        b.val ∈ move c (box (2*R)) →
        ∃ S : Set (List ↥Λ),
          (∑' u, S.indicator (NonGaussian.Bridge.ordinary (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) 1 a b) u) ≤
            ENNReal.ofReal (1/N^k) * ENNReal.ofReal (NonGaussian.twoPoint ν (b.val-a.val)) ∧
          ∀ u ∉ S, (∀ z ∈ u, z.val ∉ P) →
            threshold ν (2^i) N η ≤ (Geometry.visited (2^i) V u).card := by
  have hb : 0 < ρ := by linarith only [hη,hβ]
  have hs : 0 < σ := by linarith only [hη,hσ]
  have hu : min ρ (σ/2) ≤ 1 := (min_le_left ..).trans (by linarith only [hβ'])
  filter_upwards [Infrared.Panel.White.Bridge.Mesh.words ht hη (le_min hβ hσ) hu hγ hγ' k,
    Infrared.Panel.White.Bridge.Transit.uniform ht hη (by linarith only [hβ,hβ']) hγ' k,
    pin_volume hb hβ' hs Q hQ] with N hw ht hp
  intro β ν _ hν R i D V Λ c g P hmass hl hr hg hv he hΛ a b hx hy hY
  let τ : Length.Band := ⟨β,hν.band⟩
  have h := ht τ g hmass hr hg hΛ
  rw [hν.state]
  have hR : N ≤ (R:ℝ) := hr.symm.le.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  obtain ⟨f,hf,hf'⟩ := h a b hx hy hY
  let U := V ∪ (Geometry.belt g ∩ P)
  have hm : U ⊆ Geometry.belt g := union_subset (hv.trans (filter_subset _ _)) inter_subset_left
  have hd := hw τ (J := ∅) (w := 0) (V := U) (Λ := Λ) g hmass hr hg
  rw [core_empty] at hd
  have hsub : short ∅ (Geometry.belt g) f (unit (StatisticalMechanics.PhaseDiagram.XY.freeState β) R/N^η) ⊆
      {h | (NonGaussian.Relative.clock f).spent (Geometry.belt g) h < unit (StatisticalMechanics.PhaseDiagram.XY.freeState β) R/N^η} := fun _ hh => hh.2
  obtain ⟨S,h₁,h₂⟩ := hd hm (hp g hl hR he) a b f hf hx hy hY
    ((measureReal_mono hsub).trans hf')
  refine ⟨S,h₁,fun u hu hj => ?_⟩
  have hc := h₂ u hu (by simp)
  unfold U at hc
  rwa [visited_pin g u hj] at hc

/-- A single grid is adequate in every containing free volume. -/
theorem prepare (ht : Current.BoundedTwist) (o : Origin) (K : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν →
      ∀ {R i : ℕ} {D S : Finset Site} {c : Site} (g : Gap c R D), (R:ℝ) * Thermal.m β ≤ 1 →
      Thin S Q → (R:ℝ)/2^i = N → 1/g.width ≤ N^o.a.γ →
      ∃ t : Grid β ν R N, t.Matches o.a o.C i ∧ 1/g.width ≤ N^t.β ∧
        ∀ Λ : Finset Site, move c (box (4*R)) ⊆ Λ →
          Detect.Window.Bridge.Mean β ν (t.law (t.U g S)) g.left.band g.right.band
            (fun ω => S ∪ t.A (t.U g S) ω) Λ R (2/N^K) := by
  filter_upwards [Geometry.exponential o.a.cost K,
    pinned ht o.a.time o.a.distance (by linarith only [o.a.small]) o.a.boundary o.a.width
      o.a.transit K Q hQ,
    grids o.growth.pos o.a.pos o.a.tiny o.mesh o.fine o.C] with N he hp hg
  intro β ν _ hν R i D S c g hm hT hr hw
  obtain ⟨t,hα,hC,hβ,hj,hi⟩ := hg β ν R (2^i) (o.growth.row β ν hν R hm) (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hr)
  refine ⟨t,⟨hα,hC,hβ,hj,hi⟩,hw.trans (Real.rpow_le_rpow_of_exponent_le t.size.one
    (o.a.order.trans_eq hβ.symm)),fun Λ hΛ => ?_⟩
  have hv : move c (box (2*R)) ⊆ Λ :=
    Subset.trans (map_subset_map.mpr
      ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))) hΛ
  refine t.avoid g g hv (η := o.a.η) (by rwa [hα]) ?_
  have hs := t.loss (Geometry.core_cover g S t.w)
  change ((t.U g S \ t.V (t.U g S)).card : ℝ) ≤ R^3 * N^(-(t.σ/2)) at hs
  rw [Grid.σ,hα,hj] at hs
  rw [hi]
  intro a b hx hy
  refine hp β ν hν g S hm hT hr hw ?_ ?_ hv a b (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).2
    (band_cover g.right hy)
  · rw [← hβ]
    exact Geometry.allowed_subset
  · rw [← hβ]
    exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
