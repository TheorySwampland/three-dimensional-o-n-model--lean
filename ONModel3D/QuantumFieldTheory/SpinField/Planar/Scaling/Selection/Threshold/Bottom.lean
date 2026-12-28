module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Comparison
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Choose

/-! A finite limit of nonmagnetic ground energies is again a ground
energy. In particular, the absence of a given bottom is an open condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

/-- The moving unit ground states give a nonzero positive limiting
eigenstate orthogonal to every magnetic vector on the limiting band. -/
theorem Comparison.bottom_limit {P : Fiber} {Q : ℕ → Fiber} {M e : ℝ}
    (c : Comparison P Q M) (χ : ∀ n, (Q n).Charge)
    (hM : ∀ n, (Q n).bottom (χ n) ≤ M)
    (he : Tendsto (fun n => (Q n).bottom (χ n)) atTop (𝓝 e)) : e ∈ P.bottoms := by
  let x (n : ℕ) := (Q n).ground (χ n)
  have hx : OnBand Q M x := fun n =>
    ⟨level_le_band (hM n) ((Q n).eigen _), (Q n).unit _⟩
  obtain ⟨σ, v, hσ, hv⟩ := c.extract (fun n (_ : Fin 1) => x n) (fun _ => hx)
  obtain ⟨hband, hunit, hlim⟩ := hv 0
  have hs := hσ.tendsto_atTop
  have hl := c.level_of_tendsto hx he (fun n => (Q n).eigen _) hs hlim
  have hp := (c.cone x hx (fun n => (Q n).pos _)).mem P.closed hs hlim
  refine P.mem_bottoms hl hp fun hm => ?_
  have hz : ⟪v 0, v 0⟫_ℝ = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds (x := v 0)).inner (𝕜 := ℝ) hlim) tendsto_const_nhds
      (Eventually.of_forall fun j =>
        (c.change (σ j)).inner_ground (χ (σ j)) (hM _) hband hm)
  rw [real_inner_self_eq_norm_sq, hunit, one_pow] at hz
  exact one_ne_zero hz

namespace Stable

variable {X : Type*} [TopologicalSpace X] {F : X → Fiber}

/-- There is no restriction on how the labels vary along the sequence. -/
theorem bottom_limit (h : Stable F) {q : ℕ → X} {p : X} (hq : Tendsto q atTop (𝓝 p))
    {d : ℕ → ℝ} {e : ℝ} (hd : Tendsto d atTop (𝓝 e))
    (hmem : ∀ n, d n ∈ (F (q n)).bottoms) : e ∈ (F p).bottoms := by
  obtain ⟨L, hL⟩ := hd.bddAbove_range
  obtain ⟨σ, hσ, M, hM, ⟨c⟩⟩ := h p q hq L
  choose χ hχ using hmem
  refine c.bottom_limit (fun n => χ (σ n)) (fun n => ?_) ?_
  · exact (hχ _).trans_le ((hL (mem_range_self _)).trans hM)
  · exact (hd.comp hσ.tendsto_atTop).congr fun n => (hχ _).symm

variable [FirstCountableTopology X]

theorem closed_graph (h : Stable F) :
    IsClosed {z : X × ℝ | z.2 ∈ (F z.1).bottoms} := by
  refine IsSeqClosed.isClosed fun u z hu ht => ?_
  obtain ⟨hp, he⟩ := (Prod.tendsto_iff u z).mp ht
  exact h.bottom_limit hp he hu

theorem isOpen_avoiding (h : Stable F) (e : ℝ) :
    IsOpen {p : X | e ∉ (F p).bottoms} :=
  h.closed_graph.isOpen_compl.preimage (continuous_id.prodMk (continuous_const (y := e)))

/-- A neighborhood of the law also avoids an interval of bottom energies. -/
theorem local_gap (h : Stable F) {p : X} {e : ℝ} (he : e ∉ (F p).bottoms) :
    ∃ δ > (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ d ∈ (F q).bottoms, δ ≤ |d - e| := by
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp
    (h.closed_graph.isOpen_compl.mem_nhds (x := (p, e)) he)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hU] with q hq d hd
  exact le_of_not_gt fun hlt =>
    hsub (Set.mk_mem_prod hq (hball (show d ∈ Metric.ball e δ by
      rwa [Metric.mem_ball, Real.dist_eq]))) hd

/-- On a compact family avoiding the level everywhere, the gap is uniform. -/
theorem uniform_gap [CompactSpace X] (h : Stable F) {e : ℝ}
    (he : ∀ p, e ∉ (F p).bottoms) :
    ∃ δ > (0 : ℝ), ∀ p, ∀ d ∈ (F p).bottoms, δ ≤ |d - e| := by
  have hc := isClosedMap_snd_of_compactSpace _ h.closed_graph
  have hn : e ∉ Prod.snd '' {z : X × ℝ | z.2 ∈ (F z.1).bottoms} := by
    rintro ⟨z, hz, rfl⟩
    exact he z.1 hz
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hn)
  refine ⟨δ, hδ, fun p d hd => le_of_not_gt fun hlt => ?_⟩
  exact hball (show d ∈ Metric.ball e δ by rwa [Metric.mem_ball, Real.dist_eq])
    ⟨(p, d), hd, rfl⟩

end Stable
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
