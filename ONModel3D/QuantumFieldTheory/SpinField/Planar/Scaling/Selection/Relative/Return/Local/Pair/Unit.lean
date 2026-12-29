module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Ordinary

/-! The unit-axis neutral Gram form has the prescribed identity
residue. The fixed frame enters through the ordinary correlation of
the very same projected columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap average)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    {z : Level s he 3} (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Letter.Period.Neutral s)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v 3) (EnergyIndex v 3) B

local notation "τ" => residue a.drift M a.experiment.zero

private theorem paired_sum {ι : Type} [Fintype ι] (u : Site)
    (X : ι → regular v.fixed) (c d : ι → ℝ) :
    average v.fixed (times (∑ i, c i • X i)
      (shiftMap v.fixed v.homogeneous u (∑ j, d j • X j))) =
      ∑ j, (∑ i, c i * average v.fixed (times (X i)
        (shiftMap v.fixed v.homogeneous u (X j)))) * d j := by
  change average v.fixed (multiply (∑ i, c i • X i)
      (shiftMap v.fixed v.homogeneous u (∑ j, d j • X j))) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  change average v.fixed (times _ _) = _
  rw [times_comm]
  change average v.fixed (multiply (shiftMap v.fixed v.homogeneous u (X j))
      (∑ i, c i • X i)) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (fun x => c i * average v.fixed x) (times_comm ..)

theorem pull_origin (u : Site) (i j : Fin r) :
    τ (pull p a M w (matrix z z a M u) i j) =
      average v.fixed (times (p.ordinary w i)
        (shiftMap v.fixed v.homogeneous u (p.ordinary w j))) := by
  rw [Projection.ordinary,Projection.ordinary,paired_sum,pull_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Projection.table,
    Matrix.of_apply,map_sum,map_mul,residue_eval,matrix_origin]

theorem depth_origin (u : Site) (n : ℕ) (i j : Fin r) :
    τ (pull p a M w (atDepth z z a M u n) i j) =
      ((width m:ℝ)^6)^n * average v.fixed (times (p.ordinary w i)
        (shiftMap v.fixed v.homogeneous ((width m)^n • u) (p.ordinary w j))) := by
  rw [← pull_origin p a M w]
  change (pull p a M w (atDepth z z a M u n)).map τ i j =
    _ * (pull p a M w (matrix z z a M ((width m)^n • u))).map τ i j
  simp only [pull_apply,atDepth,Matrix.map_mul,power_origin,
    show (3:ℝ)+3 = 6 by norm_num,Real.rpow_ofNat,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

theorem axis_ne : axisSite ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  simp [axisSite] at h₀

theorem gram_origin (h : Plane.Vertex.Joint Q) :
    (gram p a M w axisSite).map τ = 1 := by
  ext i j
  rw [Matrix.one_apply]
  apply tendsto_nhds_unique (gram_limit p a M w axis_ne i j (residue a.drift M a.experiment.zero).toLinearMap)
  exact (p.ordinary_pair w h i j).congr (fun n => (depth_origin p a M w axisSite n i j).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
