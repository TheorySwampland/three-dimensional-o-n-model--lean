module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Gram

/-! The original power of the pair transfer acts by the same inverse
on each label, followed by the two physical scale factors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Neutral

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "I" => EnergyIndex v d
local notation "Table" => Matrix I I B
local notation "W" => Band.ofLow z

theorem normalization_power (H : Table) (n : ℕ) :
    ((Pair.normalize z z a M)^n) H =
      (((width m:ℝ)^(d+d))^n) •
        (((Pair.inverse z a M)^n)ᵀ * H * (Pair.inverse z a M)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (Pair.normalize z z a M), mul_apply_eq_comp, Pair.normalize_apply, ih,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_succ' ((width m:ℝ)^(d+d)),
      pow_succ (Pair.inverse z a M), Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem reading_synth (u : Site) (c e : I → R) :
    a.eval M (Pair.raw s u (Band.Frame.synth W c) (Band.Frame.synth W e)) =
      ∑ j, (∑ i, a.eval M (c i) * Pair.matrix z z a M u i j) * a.eval M (e j) := by
  have hs (u : I → R) : Band.Frame.synth W u = ∑ i, u i • z.column i :=
    Band.Frame.synth_apply W u
  simp only [hs, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_mul, Finset.mul_sum,
    Finset.sum_mul, Pair.matrix, Matrix.of_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem reading_scaled (u : Site) (c e : I → R) (x : ℝ) :
    a.eval M (Pair.raw s u ((C x : R) • Band.Frame.synth W c) ((C x : R) • Band.Frame.synth W e)) =
      (x*x) • a.eval M (Pair.raw s u (Band.Frame.synth W c) (Band.Frame.synth W e)) := by
  rw [map_smul (Pair.raw s u), LinearMap.smul_apply,
    map_smul (Pair.raw s u (Band.Frame.synth W c)), smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [← map_mul C, map_mul, c_eq_algebraMap, AlgHom.commutes, ← Algebra.smul_def]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Neutral
end
