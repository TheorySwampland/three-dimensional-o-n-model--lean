module

import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Error

/-! A sufficiently accurate stationary marker still has positive
one-charge amplitude. The tolerance can be fixed before choosing the
late lattice period or the limiting packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical Reference MeasureTheory Filter
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Chain.Lookup.Symmetry.Interval.Leg
open Meet.Restart.Tagged (reader)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {Δ : ℝ}
    {P W : Reader (A × Tag.Bits)} {ψ : RealTest}

theorem amplitude_error (s : Radial.System Q Δ) {τ : ℝ}
    (h : ∀ i : Fin 2, (∫ ω, |marker W i ω - marker P i ω| ∂(normalizedLaw Q).toMeasure) ≤ τ)
    (i j : Fin 2) :
    |entry s W i j - entry s P i j| ≤
      Chain.Lookup.Symmetry.Interval.Leg.weight Δ * Real.sqrt (2*τ) := by
  have hu := Low.square_error (μ := (normalizedLaw Q).toMeasure)
    (fun _ : Fin 1 => marker W i) (fun _ => marker P i)
    (fun _ => marker_measurable _ _) (fun _ => marker_measurable _ _)
    (fun _ => marker_le _ _) (fun _ => marker_le _ _) (fun _ => h i)
  simp only [Fintype.prod_unique,Nat.cast_one,mul_one] at hu
  rw [entry,entry,← map_sub]
  refine (amplitude_bound s j _).trans (mul_le_mul_of_nonneg_left ?_ (Chain.Lookup.Symmetry.Interval.Leg.weight_pos Δ).le)
  exact (Lp.norm_toLp _ ((marker_mem Q W i).sub (marker_mem Q P i))).trans_le hu

open Recovery.Layer.Match
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ : ℝ} {φ : Group3 →* Equiv.Perm A}

theorem amplitude_positive (s : Radial.System Q Δ) (c : Spacing)
    (h : Tag.Fits ν ε f R e d) (hξ : 0 < ξ)
    (h₀ : 0 < Chain.Lookup.Symmetry.Interval.Leg.start s c ψ e ξ) (hc : Chain.Lookup.Symmetry.Interval.Leg.Cell (bits φ) (rebase Q c (reader h ψ ξ))) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ m : ℕ,
      ∀ v : Model Q Δ m (A × Tag.Bits), Marked Q v.W ψ e.val (ξ*(c.val/gain Q)) τ →
        0 < entry v.system v.W 0 0 := by
  let L := Chain.Lookup.Symmetry.Interval.Leg.weight Δ
  have hu : Tendsto (fun τ : ℝ => L * Real.sqrt (2*τ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,Real.sqrt_zero] using ((ht.const_mul 2).sqrt.const_mul L)
  filter_upwards [hu.eventually_lt_const h₀] with τ hτ m v hv
  let U := rebase Q c (reader h ψ ξ)
  have he (i : Fin 2) (ω : Field 2) : marker U i ω =
      e.val * Real.sin (ξ*(c.val/gain Q) * ω (componentTest i ψ)) := by
    rw [marker,show U = rebase Q c (reader h ψ ξ) from rfl,rebase_law,Meet.Restart.Tagged.mark]
    simp only [smul_apply,smul_eq_mul,mul_assoc]
  have hb := amplitude_error (W := v.W) (P := U) s (τ := τ)
    (fun i => by simp only [he]; exact hv i) 0 0
  have hs : entry s U 0 0 = Chain.Lookup.Symmetry.Interval.Leg.start s c ψ e ξ := by
    rw [show U = rebase Q c (reader h ψ ξ) from rfl,hc.entries s v.orthogonal,ite_eq_left rfl,
      initial_coefficient s c h hξ]
  rw [hs] at hb
  change 0 < entry s v.W 0 0
  have hh := (neg_le_abs _).trans_lt (hb.trans_lt hτ)
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
