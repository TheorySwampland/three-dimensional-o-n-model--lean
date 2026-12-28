module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Wired
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The comparisons of `temperature/window.md` after exhausting the
original graph. No thermodynamic limit is needed for the wired
observable, which is already constant on the tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Exclusion
open NonGaussian.Threshold (betaChi_pos)
open Endpoint (spin angles)
open scoped ComplexConjugate Topology

variable {K R n : ℕ} {b t : ℝ}

private theorem pairing_real {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {s : Ω → SpinConfiguration 2}
    (hs : Continuous s) (P : ProbabilityMeasure Ω) (t : ℝ) (n : ℕ) :
    pairing s P t n =
      ∫ ω, (magnetic t n (s ω) ^ 4 * conj (magnetic 1 n (s ω) ^ 4)).re ∂P.toMeasure := by
  have hc : Continuous fun ω => magnetic t n (s ω) ^ 4 * conj (magnetic 1 n (s ω) ^ 4) :=
    (((continuous_magnetic t n).comp hs).pow 4).mul
      (Complex.continuous_conj.comp (((continuous_magnetic 1 n).comp hs).pow 4))
  exact (integral_re (μ := P.toMeasure)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem tendsto_pairing (K R : ℕ) (hb : 0 ≤ b) (t : ℝ) (n : ℕ) :
    Tendsto (fun Λ : Finset Site => pairing (spin Λ) (angles (graph Λ K R hb)) t n)
      atTop (𝓝 (pairing id (state K R b) t n)) := by
  simp_rw [pairing_real (Endpoint.continuous_spin _), pairing_real continuous_id]
  exact tendsto_average K R hb (F := fun σ =>
    (magnetic t n σ ^ 4 * conj (magnetic 1 n σ ^ 4)).re)
    (Complex.continuous_re.comp (((continuous_magnetic t n).pow 4).mul
      (Complex.continuous_conj.comp ((continuous_magnetic 1 n).pow 4))))

theorem tendsto_eighth (K R : ℕ) (hb : 0 ≤ b) (t : ℝ) (n : ℕ) :
    Tendsto (fun Λ : Finset Site => eighth (spin Λ) (angles (graph Λ K R hb)) t n)
      atTop (𝓝 (eighth id (state K R b) t n)) :=
  tendsto_average K R hb (F := fun σ => ‖magnetic t n σ‖ ^ 8)
    ((continuous_magnetic t n).norm.pow 8)

/-- Both positivity and Ginibre comparison hold at fixed lattice length. -/
theorem pairing_nonneg (K R : ℕ) (hb : 0 ≤ b) (ht : 0 < t) (hn : 0 < n) :
    0 ≤ pairing id (state K R b) t n := by
  refine ge_of_tendsto (tendsto_pairing K R hb t n) ?_
  filter_upwards [eventually_ge_atTop (sites t n), eventually_ge_atTop (sites 1 n)]
    with Λ hi ho
  exact Endpoint.pairing_nonneg _ hi ho ht hn

theorem pairing_mono (K R : ℕ) (ht : 0 < t) (hn : 0 < n) :
    MonotoneOn (fun b => pairing id (state K R b) t n) (Set.Ici 0) := by
  intro b hb b' _ hle
  have hb' : 0 ≤ b' := le_trans hb hle
  refine le_of_tendsto_of_tendsto (tendsto_pairing K R hb t n) (tendsto_pairing K R hb' t n) ?_
  filter_upwards [eventually_ge_atTop (sites t n), eventually_ge_atTop (sites 1 n)]
    with Λ hi ho
  exact Endpoint.pairing_mono (graph Λ K R hb) (graph Λ K R hb') rfl (graph_mono Λ K R hb hle) hi ho ht hn

/-- One eighth-moment constant, independent of both ring parameters,
the weakening and the choice of magnetic window. -/
theorem uniform_eighth {p C : ℝ} (hp : 0 < p)
    (hreg : ∀ r, Charge.Regular (boxSum (XY.freeState betaChi)) p C r) :
    ∃ M : ℝ, 0 < M ∧ ∀ K R : ℕ, ∀ b ∈ Set.Icc 0 betaChi, ∀ t : ℝ, ∀ n : ℕ,
      0 < t → 2 ≤ ⌊t * (n : ℝ)⌋₊ → eighth id (state K R b) t n ≤ M := by
  obtain ⟨M, hM, hu⟩ := Endpoint.uniform_eighth hp hreg
  refine ⟨M, hM, fun K R b hb t n ht hn => le_of_tendsto (tendsto_eighth K R hb.1 t n) ?_⟩
  filter_upwards [eventually_ge_atTop (sites t n)] with Λ hΛ
  exact hu Λ (graph Λ K R hb.1) rfl (graph_le Λ K R hb.1 hb.2) t n ht hn hΛ

/-- The endpoint comparison in the infinite free system tilted on the
ring, with second moments still computed under this unwired law. -/
theorem compare (hK : 2 ≤ K) (hR : 1 ≤ R) (hb : 0 ≤ b)
    (hx : ∀ x ∈ sites t n, ‖x‖ < R) (hy : ∀ x ∈ sites 1 n, (K : ℝ) * R < ‖x‖) :
    |pairing id (state K R b) t n| ≤ wired K R b 4 *
      Real.sqrt (eighth id (state K R b) t n) *
      Real.sqrt (eighth id (state K R b) 1 n) := by
  refine le_of_tendsto_of_tendsto (tendsto_pairing K R hb t n).abs
    (((tendsto_eighth K R hb t n).sqrt.const_mul _).mul (tendsto_eighth K R hb 1 n).sqrt) ?_
  filter_upwards [eventually_ge_atTop (sites t n), eventually_ge_atTop (sites 1 n),
    eventually_ge_atTop (box (K * R))] with Λ hi ho hΛ
  have h := Endpoint.compare (graph Λ K R hb) (by omega : 1 ≤ K) hi ho hx hy
  rw [harmonic_eq_wired hK hR hΛ hb] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
