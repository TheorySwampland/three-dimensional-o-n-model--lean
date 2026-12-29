module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Read
import Mathlib.Tactic.Ring

/-! The initial unit error is measured in the local free cube.
The constant uses the original magnetic windows, independent of
the restart and terminal half-widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (center)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (freq : ℝ) (b : Spacing → Spacing) (L : ℕ)

open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open StatisticalMechanics Stress.Fixed.Construction.Mesh.Root

theorem unit_error :
    ∃ C ≥ (0:ℝ), ∀ (b : Spacing → Spacing) (L : ℕ),
      let a := (b (Meet.Restart.mesh L)).val / (boxUnit hν (Meet.Restart.mesh L)).val
      let U := Tagged.tight h freq hψ
      square (sensor U hS (boxUnit hν) L) (sensor U hS b L) ≤ C * (a-1)^2 := by
  obtain ⟨M,hM,hF⟩ := Stair.main_bound hν (Tag.menu ψ f)
  obtain ⟨C,hC⟩ := h.channel_stable freq
  refine ⟨C^2 * M, mul_nonneg (sq_nonneg _) hM,?_⟩
  intro b L a U
  let Y := Stair.total ν 0 L (Tag.menu ψ f) (fun _ : Unit => ψ) Prod.snd 0
  let π := freeCube (reference L)
  have hπ : FreeExterior π (StatisticalMechanics.move (Block.center 0 L 0) (box L)) := by
    rw [Block.center,smul_zero,zero_add]
    exact (window_free_exterior L).mono
      (Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega)))
  have hi : Integrable (fun σ => Normalize.power (Y σ)) π.toMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    exact Normalize.continuous_power (show Continuous Y from Stair.continuous_readings ..)
  have hb : (∫ σ, Normalize.power (Y σ) ∂π.toMeasure) ≤ M :=
    hF hπ (fun _ : Unit => ψ) Prod.snd
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.const_mul (C^2 * (a-1)^2)) (.of_forall fun σ => ?_)).trans ?_
  · let x := Normalize.main (Y σ)
    have hd : Draw.variation (Tag.channel e R freq x) (Tag.channel e R freq (a • x)) ≤
        C * ‖a • x - x‖ := hC.bound _ _
    have hn : 0 ≤ Draw.variation (Tag.channel e R freq x)
        (Tag.channel e R freq (a • x)) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have he : a • x - x = (a-1) • x := by rw [sub_smul,one_smul]
    have hs := pow_le_pow_left₀ hn hd 2
    rw [he,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← mul_assoc] at hs
    rw [Tagged.original hν hS h hψ freq]
    unfold Sensor.distance
    rw [read hν hS h hψ]
    exact hs.trans (mul_le_mul_of_nonneg_left (Normalize.main_squared (Y σ))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
