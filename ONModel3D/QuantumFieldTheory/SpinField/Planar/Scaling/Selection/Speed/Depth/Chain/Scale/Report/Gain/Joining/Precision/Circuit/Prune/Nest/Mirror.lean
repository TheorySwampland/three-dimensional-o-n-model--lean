module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Incoming
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Attach the outer event and propagate it over one empty dyadic gap before taking the lattice mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical NonGaussian MeasureTheory Filter Finset
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Thermal.Bond.Single (field reciprocalScale)
open Shield.Cascade
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {s : Radial.System Q Δ}
    {ι : Type} {a : ι → Ring} {S T : Finset ι} {i j : ι}
    {b : Ring} {f : Point 2 → Point 2} {k : Point 2 → ℝ}
    {X Y : ι → Field 2 → ℝ}
local notation "ρ" => QFTInfra.Foundation.radius (d := 2)
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "t₀" => dyadic n
local notation "e₀" => rarity n
local notation "q₀" => saving n D

namespace Plan

variable (p : Plan s D n)

theorem mirror (hs : Separated t₀ a S) (he : p.Smaller a S)
    (h : Tame (a j).pos (a j).size f k) (hb : ∀ i ∈ S, (a i).Below t₀ (a j))
    (hx : Survey μ e₀ a (insert j S) f X) :
    let W := (X j * ∏ i ∈ S, X i) ∘ Annulus.move (-(a j).pivot f k)
    Real.sqrt (∫ ω, W ω * W (Joint.reflect (h.mirrorRadius n).val ω) ∂m₀) ≤
      p.δ * q₀^S.card := by
  let c := -(a j).pivot f k
  have hY := hx.mono (subset_insert j S)
  have hm := p.incoming_norm hs he h hb hY
  obtain ⟨hf,ho⟩ := hx.instrument h
  have hu (ω) : (X j ∘ Annulus.move c) ω ∈ Set.Icc (0:ℝ) 1 :=
    hx.range _ (mem_insert_self ..) _
  have hi : (∫ ω, (X j ∘ Annulus.move c) ω ∂m₀) ≤ e₀ :=
    (Annulus.move_integral s.normalized c (X j)).trans_le (hx.rare _ (mem_insert_self ..))
  have hr : h.sphere.val = h.entry.val/2 := by
    change _ = 2*h.sphere.val/2
    rw [mul_div_cancel_left₀ _ two_ne_zero]
  have hw := witness p.separate (hY.load h p.wide.le hb) hr hm h.entry_le hf ho hu hi
  exact witness_mirror p.separate p.damping p.norm hw (h.transfer_size n) (h.base_in n) p.gain

theorem expense (m : ℕ) :
    p.B * (t₀^(-(p.p:ℝ)) + 2*p.δ) * q₀^m ≤ q₀^(m+1)/p.K := by
  rw [le_div_iff₀ p.positive,pow_succ,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right p.gap (pow_pos (saving_pos n D) _).le).trans_eq (mul_comm ..)

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
