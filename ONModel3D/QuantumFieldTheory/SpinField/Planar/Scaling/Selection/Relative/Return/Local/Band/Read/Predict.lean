module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read.Posterior

/-! An exterior calibration on a finite energy band gives the
left eigenfunctional for the actual reverse prediction. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical MeasureTheory Reference Stress
open Letter.Packet.Field
open Stress.Insertion.Radial (Eigen band_gap band_mono)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular reverse)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d T : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {w : space Q Δ}

theorem predict (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w)
    (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (x : regular v.fixed) :
    read v hw (reverse v.estimates x) = ((width m:ℝ)^d)⁻¹ * read v hw x := by
  obtain ⟨e,he⟩ := ho w (band_mono hd hw.band)
  obtain ⟨α,hα,_,hgap⟩ := band_gap v.system.geometry.conformal v.system.geometry.bounded
    (lt_add_of_pos_right T zero_lt_one) (v.system.finite (T+1))
  exact predict_of_exterior v hw e
    (by exact ((by norm_num : (0:ℝ) ≤ 3).trans hT).trans hα.le)
    (hd.trans_lt hα) (by rw [hgap]; exact he) x

theorem readings_predict (hT : 3 ≤ T) (ho : Outer v T) (x : regular v.fixed)
    (i : ModeIndex Q Δ T) :
    readings v T (reverse v.estimates x) i =
      ((width m:ℝ)^(modeDegree v T i))⁻¹ * readings v T x i :=
  predict v ((modeFrame v T).law i) hT (modeDegree_range v T i).2 ho x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
