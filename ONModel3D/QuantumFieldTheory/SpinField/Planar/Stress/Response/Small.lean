module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Orbit

/-! A fixed-ratio prediction estimate transfers to the two Ward detectors.
The three-box inequality is applied at positive macroscopic separation.
Only after that estimate are the positions summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology
open NonGaussian

/-- The estimate (4) on every fixed positive fraction of the lattice scale,
with the support inside the resampled part of the box. -/
def Small (p : Part) (Y : ℕ → Observable) : Prop :=
  (∀ᶠ n in atTop, IntegrableProbe p (Y n)) ∧
    ∀ ρ : ℝ, 0 < ρ →
      (∀ᶠ n in atTop, DependsOn (Y n) (box (⌊ρ * n⌋₊ - 1) : Set Site)) ∧
        Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * prediction (Y n) ⌊ρ * n⌋₊) atTop (𝓝 0)

/-- Reinsert the signed cell intensity. -/
def scaled (Y : ℕ → Observable) (n : ℕ) : Observable :=
  (-(n : ℝ) ^ 3) • Y n

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {p : Part} {Y : ℕ → Observable} {L : Set (Config 2 3)}

theorem Small.tendsto_orientation (hs : Small p Y) (h : ThreeBox ν z)
    (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) (l : Colors) (k : Fin 3) :
    Tendsto (fun q : ℕ × Sites => wordAt ν z (mesh q.1) l
      (orientation (scaled Y q.1) k) q.2) (meshFilter mesh L) (𝓝 0) := by
  obtain ⟨ρ, hρ, C, _, hC⟩ := h L hL hi
  obtain ⟨hd, ht⟩ := hs.2 ρ hρ
  have hc := ht.const_mul C
  rw [mul_zero] at hc
  refine squeeze_zero_norm' ?_ (hc.comp (tendsto_meshIndex mesh L))
  apply eventually_meshFilter.mpr
  filter_upwards [hs.1, hd, hC] with n hn hd' hC' x hx
  have hscale : orientation (scaled Y n) k = (-(n : ℝ) ^ 3) • orientation (Y n) k := rfl
  change ‖wordAt ν z (mesh n) l (orientation (scaled Y n) k) x‖ ≤
    C * ((n : ℝ) ^ 3 * prediction (Y n) ⌊ρ * n⌋₊)
  rw [hscale, wordAt_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC' x hx p (Y n) hn hd' k l) (by positivity)

theorem Small.tendsto_orbit (hs : Small p Y) (hν : IsFreeBoundaryState betaChi ν)
    (h : ThreeBox ν z) (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y)
    (l : Colors) (A : Tensor) :
    Tendsto (fun q : ℕ × Sites => wordAt ν z (mesh q.1) l
      (orbitSum A p (scaled Y q.1)) q.2) (meshFilter mesh L) (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ =>
    (hs.tendsto_orientation h hL hi l k).const_mul (orbitWeight A p k)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [(tendsto_meshIndex mesh L).eventually hs.1] with q hq
  exact (wordAt_orbit hν ((hq.smul _).integrable_state hν) z (mesh q.1) l p A q.2).symm

theorem Small.tendsto_test (hs : Small p Y) (hν : IsFreeBoundaryState betaChi ν)
    (h : ThreeBox ν z) (u : Test) (l : Colors) (t : Index) :
    Tendsto (fun n => gridSum (mesh n) (test u p l t)
      (wordAt ν z (mesh n) l (orbitSum (Insertion.pair t) p (scaled Y n)))) atTop (𝓝 0) := by
  have hc := test_compact u p l t
  have hi := test_separated u p l t
  have hu := hs.tendsto_orbit hν h hc hi l (Insertion.pair t)
  have ht := tendsto_gridSum (G := fun _ => 0)
    (X := fun n => wordAt ν z (mesh n) l (orbitSum (Insertion.pair t) p (scaled Y n)))
    mesh_vanishing (test_continuous u p l t) hc hi continuousOn_const
    (fun δ hδ => eventually_meshFilter.mp (by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hu δ hδ))
  simpa only [mul_zero, integral_zero] using ht

theorem Small.tendsto_measured (hs : Small p Y) (hν : IsFreeBoundaryState betaChi ν)
    (h : ThreeBox ν z) (u : Test) :
    Tendsto (fun n => measured ν z n u p (scaled Y n)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.univ : Finset Colors) fun l _ =>
    tendsto_finsetSum (Finset.univ : Finset Index) fun t _ => hs.tendsto_test hν h u l t
  simpa only [measured, Finset.sum_const_zero] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
