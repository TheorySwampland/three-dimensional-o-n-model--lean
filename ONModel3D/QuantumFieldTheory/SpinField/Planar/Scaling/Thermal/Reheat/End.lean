module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Plane
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Both ends of a continuous heated orbit. The axis monotonicity
and the trace comparison are needed only when the actual short-arm
limit equals the strip rate along an entire orbit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Equator (equality fixed)
open Equator.Law (Axis)
open Critical.Interaction (Scales)
open Equator.Window (arm arm_tendsto)
open Equator.Window.Pulse (profile_bound exponent exponent_pos)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {s : ℕ → ℝ}
  {η c C B K H E r : ℝ} {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}

theorem Plane.short (h : Plane S e Z B K H E) (hQ : Q ∈ family S)
    (hf : ∀ k, secant (quotient e) Z k Q ≤ 0) :
    Tendsto (quotient e Q) (𝓝[>] 0) (𝓝 (Z Q)) := by
  have hK := h.price
  have hk : 0 ≤ 32 * 1536 * K := by positivity
  obtain ⟨M, _, hm⟩ := profile_bound h.bound
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) hk)
    (lt_min h.step zero_lt_one) (lt_min h.width (by norm_num : (0:ℝ) < 1/4))
  have ho := h.order hQ
  have hl := hm (quotient e Q) (Z Q) ⟨ho.nonneg, h.strip _ hQ, (h.tables hQ).words ho hk⟩
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₀ := ((ht.rpow_const (p := exponent) (.inr exponent_pos.le)).const_mul M).const_sub (Z Q)
  rw [Real.zero_rpow exponent_pos.ne', mul_zero, sub_zero] at h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact hl v hv
  · filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨k, hk⟩ := ((arm_tendsto.mono_right nhdsWithin_le_nhds).eventually_lt_const
      (show 0 < v from hv)).exists
    exact (ho.secant (Real.exp_pos _) hv hk.le).trans (sub_nonpos.mp (hf k))

/-- Spectral inputs at equality. A single positive time and a single
analytic window on each limiting orbit suffice. -/
structure AxisReading (S : LatticeFamily) (q : FieldLaw 2 → ℝ → ℝ) (Z D A : FieldLaw 2 → ℝ)
    (r : ℝ) : Prop where
  pos : 0 < r
  window : ContinuousOn D (family S)
  mono : ∀ Y ∈ family S, Quiet q Z Y → D Y ≤ D (action r Y)
  rigid : ∀ Y ∈ family S, Quiet q Z Y → D (action r Y) = D Y → ∃ Δ : ℝ, Scales Y Δ
  continuous : ContinuousOn A (family S)
  zero : ∀ Y ∈ family S, A Y = 0 ↔ ∃ Δ : ℝ, Scales Y Δ
  spectrum : ∀ Y ∈ family S, Quiet q Z Y →
    Nonempty (Equator.Law.Trace.AxisSpectrum (fun t => A (action t Y)))

theorem Plane.level_scales (h : Plane S e Z B K H E)
    (ha : AxisReading S (quotient e) Z D A r)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hQ : Q ∈ level S (secant (quotient e) Z)) :
    ∃ Δ : ℝ, Scales Q Δ := by
  let f := secant (quotient e) Z
  let L := level S f
  have := OrderedPhase.fieldLaw_t2Space 2
  have hk : IsCompact L := hg.compact_level hη hc hC hS h.continuous
  have := metrizable_of_compact hk
  have hi := hg.level_evolution (f := f) hη hc hC hS
  have hu (Y) (hY : Y ∈ L) : Quiet (quotient e) Z Y :=
    fun t => h.short (hg.action_mem hη hc hC hS hY.1 t) (hY.2 t)
  have hf (Y) (hY : Y ∈ L) : (∃ Δ : ℝ, Scales Y Δ) ↔ Y ∈ fixed L action :=
    ⟨fun ⟨_, hΔ⟩ => ⟨hY, hg.fixed_of_scales hη hc hC hS hY.1 hΔ⟩,
      fun hfix => ha.rigid Y hY.1 (hu Y hY) (congrArg D (hfix.2 r))⟩
  have haxis : Axis L action (deficit f) D r :=
    ⟨ha.pos, ha.window.mono level_subset, fun Y hY => ha.mono Y hY.1.1 (hu Y hY.1),
      fun Y hY h' => ((hf Y hY.1).mp (ha.rigid Y hY.1.1 (hu Y hY.1) h')).2⟩
  have hA : ContinuousOn A L := ha.continuous.mono level_subset
  obtain ⟨M, hM⟩ := hk.bddAbove_image hA
  have he : equality L action (deficit f) = fixed L action := by
    refine hi.equality_eq_fixed hk haxis hA
      (fun Y hY => (ha.zero Y hY.1).trans (hf Y hY)) ?_
    intro Y hY
    obtain ⟨v⟩ := ha.spectrum Y hY.1.1 (hu Y hY.1)
    exact ⟨v.profile (B := M) (fun t => hM ⟨_, hi.invariant Y hY.1 t, rfl⟩)⟩
  exact (hf Q hQ).mpr (he ▸ level_equality hQ)

/-- The magnetic dimension is strictly between one half and three
quarters at either end. The two ends may have different exponents. -/
theorem Plane.end_scales (h : Plane S e Z B K H E)
    (ha : AxisReading S (quotient e) Z D A r)
    (ho : Orbit P G η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hm : ∀ t, flow P G t ∈ family S)
    (hd : Angular P G (deficit (secant (quotient e) Z)))
    (hs : Tendsto (fun i => |s i|) atTop atTop) (hl : HasFieldLimit atTop (flow P G ∘ s) Q) :
    ∃ Δ : ℝ, Scales Q Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4 := by
  obtain ⟨Δ, hΔ⟩ := h.level_scales ha hg ho.strict.gap hc hC hS
    (ho.end_mem hg hc hS hm hd hs hl)
  exact ⟨Δ, hΔ, ho.dimension hl hΔ⟩

theorem Plane.trace (h : Plane S e Z B K H E)
    (ha : AxisReading S (quotient e) Z D A r)
    (ho : Orbit P G η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hm : ∀ t, flow P G t ∈ family S)
    (hd : Angular P G (deficit (secant (quotient e) Z))) : Trace P G := by
  refine ⟨_, hd, fun Y hY hflat => h.level_scales ha hg ho.strict.gap hc hC hS ?_⟩
  obtain ⟨u, _, hu⟩ := ho.realize hY
  exact ⟨hg.closed_limit ho.strict.gap hc hS (fun i => hm (u i)) hu.1,
    fun t => deficit_eq_zero.mp (hflat t)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
