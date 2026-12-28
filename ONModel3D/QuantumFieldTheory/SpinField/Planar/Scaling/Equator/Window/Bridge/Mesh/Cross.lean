module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Pin
import Mathlib.Tactic.Linarith

/-! Reduce every fixed rectangular pin plan to short transit in the
unpunctured belt. The side gap may use a smaller exponent than the
clearance of the candidate cells from the exact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory StatisticalMechanics Finset Filter
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Relative (clock)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (core belt padding Crosses)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η σ β γ : ℝ}
    {c : Site} {R : ℕ} {D Λ : Finset Site}

theorem core_empty (g : Gap c R D) (w : ℕ) : core g ∅ w = belt g := by
  simp [core]

/-- The sole transit test involves the unconditioned free-volume law.
It is independent of the pin sets, the wall grid, and the chosen cells. -/
def Transit (ν : ProbabilityMeasure (SpinConfiguration 2)) (g : Gap c R D)
    (Λ : Finset Site) (N η : ℝ) (k : ℕ) : Prop :=
  ∀ a b : ↥Λ, a.val ∈ ball c R g.low → b.val ∉ ball c R g.high →
    b.val ∈ move c (box (2*R)) →
    ∃ f : Site → ↥Λ, (∀ z ∈ belt g, (f z).val = z) ∧
      (NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b).real
        {h | (clock f).spent (belt g) h < unit ν R/N^η} ≤
        (1/N^k * twoPoint ν (b.val-a.val))/3

theorem pinned (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hβ : 100*η ≤ β) (hβ' : 3*β ≤ 1) (hσ : 100*η ≤ σ/2)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k l : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {D V Λ : Finset Site} {c : Site}
      (g : Gap c R D) (T : Finset (Site × Site)), T.card ≤ l → (R:ℝ)/2^i = N →
      1/g.width ≤ N^γ → V ⊆ core g (T.biUnion rect) (padding R N β) →
      ((core g (T.biUnion rect) (padding R N β) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      Transit ν g Λ N η k →
      ∀ a b : ↥Λ, a.val ∈ ball c R g.low → b.val ∉ ball c R g.high →
        b.val ∈ move c (box (2*R)) →
        ∃ S : Set (List ↥Λ),
          (∑' u, S.indicator (ordinary (freeGraph betaChi_pos.le Λ) 1 a b) u) ≤
            ENNReal.ofReal (1/N^k) * ENNReal.ofReal (twoPoint ν (b.val-a.val)) ∧
          ∀ u ∉ S, (∀ z ∈ u, z.val ∉ T.biUnion rect) →
            threshold ν (2^i) N η ≤ (Ramp.Budget.Geometry.visited (2^i) V u).card := by
  have hb : 0 < β := by linarith only [hη,hβ]
  have hs : 0 < σ := by linarith only [hη,hσ]
  have hu : min β (σ/2) ≤ 1 := (min_le_left ..).trans (by linarith only [hβ'])
  filter_upwards [words hν ht hη (le_min hβ hσ) hu hγ hγ' k,pin_volume hb hβ' hs l]
    with N hw hp
  intro R i D V Λ c g T hl hr hg hv he h a b hx hy hY
  have hR : N ≤ (R:ℝ) := hr.symm.le.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  obtain ⟨f,hf,hf'⟩ := h a b hx hy hY
  let U := V ∪ (belt g ∩ T.biUnion rect)
  have hm : U ⊆ belt g := union_subset (hv.trans (filter_subset _ _)) inter_subset_left
  have hd := hw (J := ∅) (w := 0) (V := U) (Λ := Λ) g hr hg
  rw [core_empty] at hd
  have hsub : short ∅ (belt g) f (unit ν R/N^η) ⊆
      {h | (clock f).spent (belt g) h < unit ν R/N^η} := fun _ hh => hh.2
  obtain ⟨S,h₁,h₂⟩ := hd hm (hp g T hl hR he) a b f hf hx hy hY
    ((measureReal_mono hsub).trans hf')
  refine ⟨S,h₁,fun u hu hj => ?_⟩
  have hc := h₂ u hu (by simp)
  unfold U at hc
  rwa [visited_pin g u hj] at hc

/-- The sampling gap may itself be strictly inside the test gap. -/
theorem crosses (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hβ : 100*η ≤ β) (hβ' : 3*β ≤ 1) (hσ : 100*η ≤ σ/2)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k l : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {D J V Λ : Finset Site} {c : Site}
      (g : Gap c R D) (G : Gap c R J) (T : Finset (Site × Site)), T.card ≤ l →
      (R:ℝ)/2^i = N → 1/g.width ≤ N^γ → G.low ≤ g.low → g.high ≤ G.high →
      V ⊆ core g (T.biUnion rect) (padding R N β) →
      ((core g (T.biUnion rect) (padding R N β) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      Transit ν g Λ N η k →
      Crosses ν G (T.biUnion rect) V Λ (2^i) (threshold ν (2^i) N η) (1/N^k) := by
  filter_upwards [pinned hν ht hη hβ hβ' hσ hγ hγ' k l] with N h
  intro R i D J V Λ c g G T hl hr hg ha hb hv he ht a b hx hy
  exact h g T hl hr hg hv he ht a b
    (Ramp.ball_mono ha (mem_sdiff.mp hx).1)
    (fun hz => (mem_sdiff.mp hy).2 (Ramp.ball_mono hb hz)) (band_cover G.right hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
end
