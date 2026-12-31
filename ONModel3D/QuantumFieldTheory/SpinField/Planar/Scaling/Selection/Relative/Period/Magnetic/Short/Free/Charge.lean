module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Fields
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Signed

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry

/-! The common magnetic unit is multiplicative. Center, parity and signed covariance hold in every reading of the quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


theorem ratio_pos : 0 < constantCoeff u.ratio := by
  rw [u.prepared.base]
  exact Real.rpow_pos_of_pos (one_pos.trans (Smooth.base_one v)) _

theorem charge_one : χ 1 = 1 := by rw [charge,Power.one,map_one]

theorem charge_mul (x : ℝ) (hx : 0 < x) (y : ℝ) (hy : 0 < y) : χ (x*y) = χ x * χ y := by
  rw [charge,Power.product _ _ u.ratio_pos hx hy,map_mul]
  rfl

theorem charge_inv (x : ℝ) (hx : 0 < x) : χ x⁻¹ * χ x = 1 := by
  rw [← u.charge_mul M _ (inv_pos.mpr hx) _ hx,inv_mul_cancel₀ hx.ne',u.charge_one]

theorem charge_pow (x : ℝ) (hx : 0 < x) (n : ℕ) : χ (x^n) = χ x ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,u.charge_one]
  | succ n ih => rw [pow_succ,pow_succ,u.charge_mul M _ (pow_pos hx _) x hx,ih]

theorem charge_radix : χ b⁻¹ = a.eval M u.ratio := by
  rw [charge,Power.inverse_radix _ _ (Smooth.base_one v) u.ratio_pos]

theorem norm_pair : u.norm M ^ 2 *
    kernel a M (W ∘ fun _ : Fin 2 => 0) (region Axis.Mixed.unitPair) = 1 := by
  rw [norm,← u.reference M,← map_pow,← map_mul,Power.normalized _ (by rw [u.one]; exact one_pos),map_one]

theorem center (d : Spacing) : Network.Flow.Mark.Center H d (φ (χ d.val⁻¹)) :=
  marked_center a M φ W χ _ (u.charge_one M) d _
    (by rw [← map_mul,u.charge_inv M _ d.property,map_one])

theorem keeps (g : Signed (Fin 2)) : Network.Flow.Mark.Keeps H g :=
  invariant a M φ χ _ _ _ u.prepared.available (u.prepared.lower.trans u.prepared.upper) g

theorem parity : Network.Flow.Mark.Balanced H :=
  balanced a M φ χ _ _ _ u.prepared.available (u.prepared.lower.trans u.prepared.upper)

theorem similarity (hs : u.Scales M φ) : Network.Flow.Mark.Similar H :=
  similar a M φ W χ _ u.prepared.available (u.charge_mul M) hs

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
