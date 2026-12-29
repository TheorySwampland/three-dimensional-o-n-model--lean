module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Block

/-! Compress the common two-point kernel to the neutral packet. Both
labels intertwine with the true energy-three transfer. -/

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

def pull : Table →ₗ[ℝ] Matrix (Fin r) (Fin r) B :=
  (mulRightLinearMap (Fin r) ℝ (p.table a M w)).comp
    (mulLeftLinearMap (EnergyIndex v 3) ℝ (p.table a M w)ᵀ)

theorem pull_apply (H : Table) : pull p a M w H =
    (p.table a M w)ᵀ * H * p.table a M w := rfl

def gram (u : Site) := pull p a M w (kernel z z a M u)

def neutralTransfer := (1 : Matrix (Fin r) (Fin r) B) +
  (a.eval M).toRingHom.mapMatrix w.increment

theorem table_transfer (hi : Letter.Packet.Field.Low.Inner v) :
    p.table a M w * neutralTransfer a M w = transfer z a M * p.table a M w := by
  rw [neutralTransfer,transfer,unipotent,map_add,map_one,Matrix.mul_add,Matrix.mul_one,
    Matrix.add_mul,Matrix.one_mul,p.match_block a M w hi]

theorem pull_transfer (hi : Letter.Packet.Field.Low.Inner v) (H : Table) :
    pull p a M w ((transfer z a M)ᵀ * H * transfer z a M) =
      (neutralTransfer a M w)ᵀ * pull p a M w H * neutralTransfer a M w := by
  rw [pull_apply,pull_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,← table_transfer p a M w hi,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [table_transfer p a M w hi]

theorem gram_dilation (hi : Letter.Packet.Field.Low.Inner v) {u : Site} (hu : u ≠ 0) :
    ((width m:ℝ)^6) • gram p a M w (width m • u) =
      (neutralTransfer a M w)ᵀ * gram p a M w u * neutralTransfer a M w := by
  have h := dilation z z a M hu
  rw [show (3:ℝ)+3 = 6 by norm_num,Real.rpow_ofNat] at h
  rw [gram,gram,← map_smul,h,pull_transfer p a M w hi]

def entry (i j : Fin r) (L : Dual ℝ B) : Dual ℝ Table where
  toFun H := L (pull p a M w H i j)
  map_add' H G := by rw [map_add,Matrix.add_apply,map_add]
  map_smul' c H := by rw [map_smul,Matrix.smul_apply,map_smul,RingHom.id_apply]

theorem gram_limit {u : Site} (hu : u ≠ 0) (i j : Fin r) (L : Dual ℝ B) :
    Tendsto (fun n => L (pull p a M w (atDepth z z a M u n) i j)) atTop
      (𝓝 (L (gram p a M w u i j))) :=
  coordinate z z a M hu (entry p a M w i j L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
