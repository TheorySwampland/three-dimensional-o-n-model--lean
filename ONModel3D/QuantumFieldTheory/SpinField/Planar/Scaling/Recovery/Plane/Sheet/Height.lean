module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Height.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation
import Mathlib.Tactic.FinCases

/-! A bounded strong representative of a planar germ can use an even
number of vanishing physical layers inside a spatial half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Height

open Critical Filter MeasureTheory NonGaussian Scaling Set
open Footprint (patchGerm)
open Separation.Transfer (Square)
open scoped Topology

theorem eventually_slab_halfspace {a : ℕ → Spacing} {w : ℕ → ℕ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) {K : Set ℂ} {e c s : ℝ} (i : Fin 2)
    (hs : |s| = 1) (he : 0 < e) (hK : ∀ z ∈ K, s*spaceCoordinate i z ≤ c-e) :
    ∀ᶠ n in atTop, slab (a n) (w n) K (d n) ⊆ {p | s*location (a n) p i.succ < c} :=
  (hd.eventually_lt_const he).mono fun _ hn => slab_halfspace i hs hn.le hK

/-- A compact patch strictly on one side of a coordinate line has
its shrinking slab on that side for all sufficiently fine meshes. -/
theorem eventually_compact_halfspace {a : ℕ → Spacing} {w : ℕ → ℕ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) {K : Set ℂ} (hK : IsCompact K) {c s : ℝ} (i : Fin 2)
    (hs : |s| = 1) (hside : ∀ z ∈ K, s*spaceCoordinate i z < c) :
    ∀ᶠ n in atTop, slab (a n) (w n) K (d n) ⊆ {p | s*location (a n) p i.succ < c} := by
  by_cases hne : K.Nonempty
  · have hc : Continuous (spaceCoordinate i) := by
      fin_cases i
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hne (continuous_const.mul hc).continuousOn
    have he : 0 < c-s*spaceCoordinate i z := sub_pos.mpr (hside z hz)
    exact eventually_slab_halfspace hd i hs he (fun y hy => by
      rw [sub_sub_cancel]
      exact hmax hy)
  exact .of_forall fun _ _ hp => by
    obtain ⟨_,_,z,hz,_⟩ := hp
    exact (hne ⟨z,hz⟩).elim

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {K : Set ℂ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

/-- Read a unit-bounded planar germ by original spins within a
shrinking slab of positive even height along the given realization. -/
theorem exists_thin_sequence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (r : Plane.Realization ρ ν.toMeasure μ π G (fun n => Strong.Mesh.field S z (a n)))
    (X : Lp ℝ 2 μ.toMeasure) (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) :
    ∃ (d : ℕ → ℝ) (w : ℕ → ℕ) (F : ℕ → Ω → ℝ), Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => (w n:ℝ)*(a n).val) atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ 0 < w n ∧ Even (w n) ∧ Measurable (F n) ∧
        (∀ σ, |F n σ| ≤ 1) ∧ DependsOn (F n) (slab (a n) (w n) K (d n))) ∧
      Square ρ (fun n => F n ∘ π n) (⇑X ∘ G) := by
  obtain ⟨d,F,hd,hF,herr⟩ := Footprint.Approximation.exists_sequence hν hS ha hl r X hx hb
  let w (n : ℕ) := evenHeight (a n) (d n)
  refine ⟨d,w,F,hd,evenHeight_tendsto ha hd (fun n => (hF n).1.le),?_,herr⟩
  intro n
  obtain ⟨hdn,hm,hb',ht⟩ := hF n
  exact ⟨hdn,evenHeight_pos (a n) hdn,evenHeight_even (a n) (d n),hm,hb',
    ht.mono (tube_sites (evenHeight_bounds (a n) hdn.le).1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Height
end
