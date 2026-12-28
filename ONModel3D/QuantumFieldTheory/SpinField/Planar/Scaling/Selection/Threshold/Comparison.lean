module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
public import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Spectral compactness along a convergent sequence of laws. Only
approximate agreement with the heat step, the positive cone and the
symmetry type is used in the band coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Filter Set
open scoped Topology InnerProductSpace

/-- Unit vectors in a fixed energy window, in varying spaces. -/
def OnBand (Q : ℕ → Fiber) (M : ℝ) (x : ∀ n, (Q n).E) : Prop :=
  ∀ n, x n ∈ band (Q n).heat M ∧ ‖x n‖ = 1

/-- Approximation by vectors of the desired type in a single space. -/
def Approaches {E : Type*} [NormedAddCommGroup E] (s : Set E) (x : ℕ → E) : Prop :=
  ∃ y : ℕ → E, (∀ n, y n ∈ s) ∧ Tendsto (fun n => x n - y n) atTop (𝓝 0)

theorem Approaches.mem {E : Type*} [NormedAddCommGroup E] {s : Set E} {x : ℕ → E}
    (h : Approaches s x) (hs : IsClosed s) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {v : E} (hv : Tendsto (fun j => x (σ j)) atTop (𝓝 v)) : v ∈ s := by
  obtain ⟨y, hy, he⟩ := h
  have ht : Tendsto (fun j => y (σ j)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using hv.sub (he.comp hσ)
  exact hs.mem_of_tendsto ht (Eventually.of_forall fun j => hy (σ j))

/-- The low-cutoff condition asks for physical band identification
and a magnetic rank bound only strictly below three. The cutoff may
be moved upwards to avoid a spectral endpoint. -/
structure Comparison (P : Fiber) (Q : ℕ → Fiber) (M : ℝ) where
  change : ∀ n, BandMap P (Q n) M
  heat : ∀ x, OnBand Q M x → Tendsto (fun n =>
    P.heat ((change n).move (x n)) - (change n).move ((Q n).heat (x n))) atTop (𝓝 0)
  cone : ∀ x, OnBand Q M x → (∀ n, x n ∈ (Q n).positive) →
    Approaches P.positive (fun n => (change n).move (x n))
  invariant : ∀ x, OnBand Q M x → (∀ n, x n ∈ (Q n).invariant) →
    Approaches P.invariant (fun n => (change n).move (x n))
  low : ∀ d < (3 : ℝ), ∃ r, d ≤ r ∧ r < 3 ∧ ∀ᶠ n in atTop,
    (band (Q n).heat r).map (change n).move = band P.heat r ∧
      Module.finrank ℝ ((Q n).magnetic ⊓ band (Q n).heat r : Submodule ℝ (Q n).E) ≤
      Module.finrank ℝ (P.magnetic ⊓ band P.heat r : Submodule ℝ P.E)

/-- At each finite energy scale the comparison may be chosen on
a subsequence and the cutoff enlarged. -/
def Stable {X : Type*} [TopologicalSpace X] (F : X → Fiber) : Prop :=
  ∀ (p : X) (q : ℕ → X), Tendsto q atTop (𝓝 p) → ∀ L : ℝ,
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M ≥ L, Nonempty (Comparison (F p) (F ∘ q ∘ σ) M)

namespace Comparison

variable {P : Fiber} {Q : ℕ → Fiber} {M : ℝ} (c : Comparison P Q M)

/-- A whole finite table of unit vectors survives along a single
subsequence. Its limiting entries still have norm one. -/
theorem extract {k : ℕ} (x : ∀ n, Fin k → (Q n).E)
    (h : ∀ i, OnBand Q M (fun n => x n i)) :
    ∃ (σ : ℕ → ℕ) (v : Fin k → P.E), StrictMono σ ∧ ∀ i,
      v i ∈ band P.heat M ∧ ‖v i‖ = 1 ∧
      Tendsto (fun j => (c.change (σ j)).move (x (σ j) i)) atTop (𝓝 (v i)) := by
  let B := band P.heat M
  let : ProperSpace B := FiniteDimensional.proper_real B
  let y (n : ℕ) (i : Fin k) : B :=
    ⟨(c.change n).move (x n i), (c.change n).mem (h i n).1⟩
  have hc : IsCompact {z : Fin k → B | ∀ i, z i ∈ Metric.sphere (0 : B) 1} :=
    isCompact_pi_infinite fun _ => isCompact_sphere _ _
  have hy (n : ℕ) : y n ∈ {z : Fin k → B | ∀ i, z i ∈ Metric.sphere (0 : B) 1} := by
    intro i
    rw [Metric.mem_sphere, dist_zero_right]
    exact ((c.change n).norm (h i n).1).trans (h i n).2
  obtain ⟨z, hz, σ, hσ, ht⟩ := hc.isSeqCompact hy
  refine ⟨σ, fun i => (z i).val, hσ, fun i => ⟨(z i).property, ?_, ?_⟩⟩
  · exact (dist_zero_right (z i)).symm.trans (hz i)
  · exact tendsto_subtype_rng.mp (tendsto_pi_nhds.mp ht i)

/-- Passing a moving energy through the bounded time-one heat steps
does not require a spectral gap at the limiting energy. -/
theorem level_of_tendsto {x : ∀ n, (Q n).E} (hx : OnBand Q M x)
    {d : ℕ → ℝ} {e : ℝ} (hd : Tendsto d atTop (𝓝 e))
    (he : ∀ n, x n ∈ level (Q n).heat (d n))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {v : P.E}
    (hv : Tendsto (fun j => (c.change (σ j)).move (x (σ j))) atTop (𝓝 v)) :
    v ∈ level P.heat e := by
  have hm : Tendsto (fun n => (c.change (σ n)).move ((Q (σ n)).heat (x (σ n))))
      atTop (𝓝 (Real.exp (-e) • v)) := by
    apply ((hd.comp hσ).neg.rexp.smul hv).congr
    intro n
    have h : (Q (σ n)).heat (x (σ n)) = Real.exp (-d (σ n)) • x (σ n) :=
      Module.End.mem_eigenspace_iff.mp (he _)
    rw [h, map_smul]
    rfl
  have hl := ((P.heat.continuous.tendsto _).comp hv).sub hm
  exact Module.End.mem_eigenspace_iff.mpr
    (sub_eq_zero.mp (tendsto_nhds_unique hl ((c.heat x hx).comp hσ)))

/-- A charge with bottom below three stays active on the identified
band. This is a statement about a single label of the limiting law. -/
theorem active (hM : 3 ≤ M) {χ : P.Charge} (hχ : P.bottom χ < 3) :
    ∀ᶠ n in atTop, χ ∈ (c.change n).active := by
  obtain ⟨r, hr, hr3, hs⟩ := c.low _ hχ
  exact hs.mono fun n hn => (c.change n).active_of_low (hr3.le.trans hM) hn.1 hn.2 hr

end Comparison
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
