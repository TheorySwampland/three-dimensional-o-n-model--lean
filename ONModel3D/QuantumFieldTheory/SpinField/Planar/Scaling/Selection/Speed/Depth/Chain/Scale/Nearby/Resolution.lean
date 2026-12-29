module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Sine
import Mathlib.Tactic.Positivity

/-! A common gain tolerance works at all nearby magnetic laws.
The frequency is fixed first, then the accuracy of the stationary
letters. Only the fourth moment in the original lattice unit and a
lower bound on the unit ratio are used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Insertion.Radial (Good axisTime radius_axisTime)
open Stress.Fusion.Odd
open Stress.Multiple.Expansion.Window (Valid)
open Letter.Packet.Field
open Letter.Packet.Field.Low.Window (density integral_pos mass)
open Letter.Packet.Field.Model (ball)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Recovery.Layer.Match
open scoped Topology RealInnerProductSpace Classical

variable {μ Q : FieldLaw 2} {Δ : ℝ} {ψ : RealTest} {N : ℕ} {i : Site}
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Depth.Radial.Magnetic.Spin (Source)
open Recovery.Letter

variable {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] {m : ℕ}
    {c : Spacing} {e : Tag.Gain} {M b freq τ : ℝ}

theorem resolution (hp : Pack.Probe μ ψ) (e : Tag.Gain) (hb : 0 < b) (M : ℝ) :
    ∃ B > (0:ℝ), ∀ freq : ℝ, 0 < freq → freq ≤ B →
    ∃ τ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
      (v : Source Q Δ m (A × Tag.Bits)) (c : Spacing), Δ ≤ 1 → b ≤ c.val / gain Q →
      (∫ ω, (ω (componentTest 0 ψ))^4 ∂(Q.map (fun ω => c.val • ω)).toMeasure) ≤ M →
      Marked Q v.W ψ e.val (freq * (c.val / gain Q)) τ →
      ∃ (n : ℕ) (f : (↥(box n) → A × Tag.Bits) → ℝ),
        ⟪(v.cylinder f).read v.system, Magnet.state (normalizedKernel Q) Δ 0⟫ ≠ 0 := by
  obtain ⟨N,i,hi,hvalid⟩ := site hp
  let ε := (∫ x, ψ x) / (ball N).val
  have he : 0 < ε := div_pos (integral_pos hp) (ball N).property
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun x : ℝ => 2 * x * Real.sqrt M / b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_div] using
      ((ht.const_mul 2).mul_const (Real.sqrt M)).div_const b
  obtain ⟨B,hB,hB'⟩ := (hpos.and (hs.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨B,hB,fun freq hf hf' => ?_⟩
  have hn : Tendsto (fun x : ℝ => (e.val * (freq*b))⁻¹ * Real.sqrt (2*x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using
      (ht.const_mul 2).sqrt.const_mul (e.val * (freq*b))⁻¹
  obtain ⟨τ,hτ,hτ'⟩ := (hpos.and (hn.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨τ,hτ,?_⟩
  intro A _ _ _ _ Q Δ m v c hΔ hl hfour hmark
  let L := c.val / gain Q
  have hL : 0 < L := hb.trans_le hl
  obtain ⟨f,hf₀⟩ := marker v.system e (mul_pos hf hL) i hi v.W hmark
  refine ⟨N,f,overlap v hp hΔ (hvalid Δ) f (hf₀.trans_lt ?_)⟩
  refine (add_lt_add (b := ε/2) (d := ε/2) ?_ ?_).trans_eq (add_halves ε)
  · have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hf.le) e.pos.le
    have hanti := one_div_le_one_div_of_le (mul_pos e.pos (mul_pos hf hb)) hle
    simp only [one_div] at hanti
    exact (mul_le_mul_of_nonneg_right hanti (Real.sqrt_nonneg (2*τ))).trans_lt hτ'
  · refine (sine v.system hfour hf i).trans_lt ?_
    exact ((div_le_div_of_nonneg_left (by positivity) hb hl).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf' zero_le_two)
          (Real.sqrt_nonneg M)) hb.le)).trans_lt hB'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
