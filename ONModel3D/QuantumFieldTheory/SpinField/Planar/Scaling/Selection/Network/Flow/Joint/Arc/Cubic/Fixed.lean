module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.System

/-! The real reference of the projected cubic matrix is independent
of the cutoff. Both the detector and the period use this reference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic

open Letter.Period Letter.Period.Magnetic.Germ
open Change (array realArray)

section

variable {ι τ κ R S : Type} [Fintype ι] [Fintype τ] [Fintype κ] [CommRing R] [CommRing S]

omit [Fintype ι] in
private theorem mapped {σ : Type} (f : R →+* ℝ) (g : S →+* ℝ)
    {A : Matrix ι τ R} {B : Matrix τ σ R} {C : Matrix ι τ S} {D : Matrix τ σ S}
    (ha : A.map f = C.map g) (hb : B.map f = D.map g) :
    (A * B).map f = (C * D).map g := by
  rw [Matrix.map_mul,Matrix.map_mul,ha,hb]

omit [Fintype τ] [Fintype κ] in
private theorem real_same {Z : ι → MvPowerSeries ι ℝ} [DecidableEq ι]
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0) (M N : ℕ)
    (L : (κ → ℝ) →L[ℝ] τ → ℝ) :
    (realArray Z M L).map (Separated.residue hz) =
      (realArray Z N L).map (Separated.residue hz) := by
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply,realArray,realArray,array,array,Matrix.of_apply,
    Matrix.of_apply,sample_zero,sample_zero]

end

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


variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)


open Network.Flow (Family join)
open Network.Flow.Slot (shrinkBy)
open Network.Flow.Mark (Space Leg word Interior Exterior view radial)
open Letter.Period.Magnetic.Short.Free (Fields pins)
open scoped Matrix
local notation "I₃" => EnergyIndex v 3 3
variable {a} {α : ℝ} (u : Fields a α)

local notation "W" => Letter.Period.Magnetic.Short.Spin.label u.spectrum u.seed

open Letter.Period (Neutral)
open scoped RealInnerProductSpace
variable (w : Neutral s)


local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "σ₀" => Letter.Period.Separated.residue (M := M) a.experiment.zero
variable (N : ℕ)

variable {κ τ : Type} [Fintype κ] [Fintype τ] {F : Network.Flow.Frame κ}
    (P : (κ → ℝ) →L[ℝ] τ → ℝ) (Z : (τ → ℝ) →L[ℝ] Fin r → ℝ)

set_option maxHeartbeats 1200000 in
theorem fixed (hf : Network.Flow.Fit F) :
    (Letter.Period.Magnetic.Short.Cubic.basis (J := Q₀) M u π₀
      (realArray a.drift M P) (realArray a.drift M Z) w F).map σ₀ =
    (Letter.Period.Magnetic.Short.Cubic.basis (J := Separated.Quotient a.drift N)
      N u (Separated.project a.drift N)
      (realArray a.drift N P) (realArray a.drift N Z) w F).map
      (Separated.residue a.experiment.zero) := by
  let f := (Separated.residue (M := M) a.experiment.zero).toRingHom
  let g := (Separated.residue (M := N) a.experiment.zero).toRingHom
  have h₁ := mapped (ι := κ) (τ := EnergyIndex v 3 3) (σ := Fin r) (R := Q₀) (S := Separated.Quotient a.drift N) f g (bank_base M u N hf) (embedding_same M u w N)
  have h₂ := mapped (R := Q₀) (S := Separated.Quotient a.drift N) f g (real_same a.experiment.zero M N P) h₁
  exact mapped (R := Q₀) (S := Separated.Quotient a.drift N) f g (real_same a.experiment.zero M N Z) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic
