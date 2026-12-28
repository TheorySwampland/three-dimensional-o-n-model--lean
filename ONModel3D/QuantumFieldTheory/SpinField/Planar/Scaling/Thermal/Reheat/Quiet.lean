module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Trace

/-! Equality of the full short-arm limit to the rectangular rate at
each infrared endpoint. The small-arm parameter tends to zero on the
physical law, after taking the limit in the lattice row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (cluster)
open Critical.Interaction (Scales)
open Equator.Window (arm arm_tendsto Secant)
open Equator.Window.Pulse (OrderedArm)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {q : FieldLaw 2 → ℝ → ℝ}
  {Z : FieldLaw 2 → ℝ} {B K H E η : ℝ}

/-- Clipping at one preserves the precise equality case on any
limiting orbit with ordered arms. -/
theorem Physical.zero_iff (h : Physical P G q Z B K H E) (ho : Orbit P G η)
    (hQ : Q ∈ cluster P G) (hq : OrderedArm (q Q)) :
    deficit (secant q Z) Q = 0 ↔ Tendsto (q Q) (𝓝[>] 0) (𝓝 (Z Q)) := by
  rw [deficit_eq_zero]
  constructor
  · intro hd
    obtain ⟨s, hs, hl⟩ := ho.realize hQ
    obtain ⟨e, he, _, he'⟩ := h.lower
    have hlim := (h.observation ho).limit s Q (tendsto_abs_atTop_atTop.comp hs) hl
    have hlow (k : ℕ) : -e k ≤ secant q Z k Q :=
      ge_of_tendsto (hlim k).2 (Eventually.of_forall fun i => he' k (s i))
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨k, hk⟩ := (he.tendsto_atTop_zero.eventually_lt_const (sub_pos.mpr ha)).exists
      have hp : 0 < arm k := Real.exp_pos _
      have hka : a < q Q (arm k) := by
        have ht := hlow k
        unfold secant at ht
        linarith only [ht, hk]
      filter_upwards [Ioo_mem_nhdsGT hp] with v hv
      exact hka.trans_le (hq.secant hv.1 hp hv.2.le)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      obtain ⟨k, hk⟩ := ((arm_tendsto.mono_right nhdsWithin_le_nhds).eventually_lt_const
        (show 0 < v from hv)).exists
      exact ((hq.secant (Real.exp_pos _) hv hk.le).trans (sub_nonpos.mp (hd k))).trans_lt hb
  · intro ht k
    apply sub_nonpos.mpr
    refine ge_of_tendsto ht ?_
    have hp : 0 < arm k := Real.exp_pos _
    filter_upwards [Ioo_mem_nhdsGT hp] with v hv
    exact hq.secant hv.1 hp hv.2.le

/-- Test the axis comparison and trace spectrum only on fields for
which the actual short-arm slope agrees at every translated time. -/
@[expose] def Quiet (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) (Y : FieldLaw 2) : Prop :=
  ∀ t, Tendsto (q (action t Y)) (𝓝[>] 0) (𝓝 (Z (action t Y)))

theorem Physical.quiet (h : Physical P G q Z B K H E) (ho : Orbit P G η)
    (ha : Angular P G (deficit (secant q Z)))
    (hq : ∀ Y ∈ cluster P G, OrderedArm (q Y)) (hQ : Q ∈ cluster P G) : Quiet q Z Q := by
  intro t
  have hY := ho.invariant hQ t
  exact (h.zero_iff ho hY (hq _ hY)).mp ((ho.endpoint_equality ha hQ).2 t)

variable {D A : FieldLaw 2 → ℝ} {r : ℝ}

theorem Physical.trace (h : Physical P G q Z B K H E) (ho : Orbit P G η)
    (ha : Angular P G (deficit (secant q Z)))
    (hq : ∀ Y ∈ cluster P G, OrderedArm (q Y))
    (hr : 0 < r) (hc : ContinuousOn D (cluster P G))
    (hm : ∀ Y ∈ cluster P G, Quiet q Z Y → D Y ≤ D (action r Y))
    (he : ∀ Y ∈ cluster P G, Quiet q Z Y → D (action r Y) = D Y → ∃ Δ : ℝ, Scales Y Δ)
    (hA : ContinuousOn A (cluster P G))
    (hz : ∀ Y ∈ cluster P G, A Y = 0 ↔ ∃ Δ : ℝ, Scales Y Δ)
    (hs : ∀ Y ∈ cluster P G, Quiet q Z Y →
      Nonempty (Equator.Law.Trace.AxisSpectrum (fun t => A (action t Y)))) :
    Trace P G := by
  have hu (Y) (hY : Y ∈ cluster P G) := h.quiet ho ha hq hY
  exact ho.trace ha hr hc (fun Y hY => hm Y hY.1 (hu Y hY.1))
    (fun Y hY => he Y hY.1 (hu Y hY.1)) hA hz (fun Y hY => hs Y hY.1 (hu Y hY.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
