module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Diagonal
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Bases

/-! Compactness for functions evaluated at rounded lattice points.
No continuity of the individual functions is required. The limit
allows a simultaneous displacement of the point and change of mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Filter Metric TopologicalSpace
open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact (countable_subsequence)
open scoped Topology

variable {X : Type} [MetricSpace X]

structure Local (F : ℕ → X → ℝ) (x : X) : Prop where
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, |F i x| ≤ C
  variation : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in atTop, ∀ y,
    dist y x < δ → dist (F i y) (F i x) < ε

variable {F : ℕ → X → ℝ} {x : X} {u : ℕ → ℕ} {S : Set X}

theorem Local.reindex (h : Local F x) (hu : Tendsto u atTop atTop) : Local (F ∘ u) x := by
  obtain ⟨C,hC,he⟩ := h.bound
  refine ⟨⟨C,hC,hu.eventually he⟩,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h'⟩ := h.variation ε hε
  exact ⟨δ,hδ,hu.eventually h'⟩

theorem Local.joint (h : Local F x) (hc : CauchySeq (fun i => F i x)) :
    Tendsto (fun p : ℕ × X => F p.1 p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (limUnder atTop fun i => F i x)) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  rw [hv.limUnder_eq]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := h.variation _ (half_pos hε)
  have ht : Tendsto (fun p : ℕ × X => F p.1 x) (atTop ×ˢ 𝓝 x) (𝓝 v) :=
    hv.comp tendsto_fst
  filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually (ball_mem_nhds x hδ),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with p hp hx hv'
  exact (dist_triangle _ (F p.1 x) _).trans_lt
    ((add_lt_add (hp p.2 hx) hv').trans_eq (add_halves ε))

variable [SecondCountableTopology X] [Nonempty X]

private theorem Local.cauchy (h : Local F x) (ho : IsOpen S) (hx : x ∈ S)
    (hc : ∀ n, denseSeq X n ∈ S → CauchySeq (fun i => F i (denseSeq X n))) :
    CauchySeq (fun i => F i x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hn⟩ := h.variation _ he
  obtain ⟨n,hx',hs⟩ := (denseRange_denseSeq X).exists_mem_open
    (isOpen_ball.inter ho) ⟨x,mem_ball_self hδ,hx⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (hc n hs) _ he
  refine ⟨max N M,fun i hi j hj => ?_⟩
  have h₁ := hN i ((le_max_left ..).trans hi) _ (mem_ball.mp hx')
  have h₂ := hM i ((le_max_right ..).trans hi) j ((le_max_right ..).trans hj)
  have h₃ := hN j ((le_max_left ..).trans hj) _ (mem_ball.mp hx')
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h₁ h₂) h₃).trans_eq (by ring))

theorem subsequence (ho : IsOpen S) (h : ∀ x ∈ S, Local F x) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ f : X → ℝ, ∀ x ∈ S,
      Tendsto (fun p : ℕ × X => F (u p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  let I := {n : ℕ // denseSeq X n ∈ S}
  obtain ⟨u, hu, hc⟩ := countable_subsequence (fun n : I => fun i => F i (denseSeq X n.val))
    (fun n => (h _ n.property).bound)
  refine ⟨u,hu,fun x => limUnder atTop fun i => F (u i) x,fun x hx => ?_⟩
  have hl := (h _ hx).reindex hu.tendsto_atTop
  exact hl.joint (hl.cauchy ho hx fun n hn => hc ⟨n,hn⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
end
