module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Small

/-! Removal of one weak field. No uniformity in the cutoff, no
strict positivity of the observed row, and no interchange between a
path sum and a small-field limit are required. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open Filter Arrival NonGaussian NonGaussian.Bridge
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Bridge.Graph V E)
  {q : V → ℝ} {a b : V} {A B : V → Prop} {c K M : ℝ}

/-- A positive field at one root. The response to the ghost includes
its radius. The allowed upper bound on the magnetization is δ. -/
def Probe (q : V → ℝ) (a b : V) (A B : V → Prop) (c K : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∃ᶠ t in 𝓝[>] (0:ℝ), ∀ f > (0:ℝ), f ≤ δ * Real.sqrt t →
    (∀ x, B x → response (added G b) (table q t) (some x) none ≤ f) →
      (Weak.reach (added G b) (table q t) (some a) none (physical A)).toReal * c ≤ K * f

variable {G}

theorem Field.probe {u : ℝ} (h : Field G q a {b} A B u K) (hu : 0 < u) :
    Probe G q a b A B (u^2) K := by
  refine ⟨u,hu,Eventually.frequently ?_⟩
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hp,ht] with t ht₁ ht₂
  exact h 1 zero_le_one t ht₁ ht₂.le

theorem Probe.remove (h : Probe G q a b A B c K) (hq : 0 ≤ q) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hb : ∀ x, B x → response G q b x ≤ M) : (visit G q a b A).toReal * c ≤ K * M := by
  obtain ⟨δ,hδ,hs⟩ := h
  have hl : Tendsto (fun T => K*T) (𝓝[>] M) (𝓝 (K*M)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have ht : M < T := hT
  have hv : Tendsto (fun t => vacuum (added G b) (table q t)) (𝓝[>] 0) (𝓝 (vacuum G q)) := by
    rw [← vacuum_zero G q b]
    exact ((continuous_vacuum _).comp (table_continuous q)).continuousWithinAt
  apply le_of_mul_le_mul_left _ (vacuum_pos G q)
  refine ge_of_tendsto_of_frequently (hv.mul_const (K*T)) ?_
  have hs' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  refine (hs.and_eventually (hs'.and ((small_scale hδ T).and
    (small_labels G hq hb ht)))).mono ?_
  rintro t ⟨hf,ht',hsmall,hh⟩
  have hm := hM.trans_lt ht
  have hu := hf (t/2*T) (by positivity) hsmall hh
  apply le_of_mul_le_mul_left _ (half_pos ht')
  calc
    _ = t/2 * (vacuum G q * (visit G q a b A).toReal) * c := by ring
    _ ≤ vacuum (added G b) (table q t) *
        (Weak.reach (added G b) (table q t) (some a) none (physical A)).toReal * c :=
      mul_le_mul_of_nonneg_right (reach_extend G hq ht'.le a b A) hc
    _ ≤ vacuum (added G b) (table q t) * (K * (t/2*T)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (vacuum_pos ..).le
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
