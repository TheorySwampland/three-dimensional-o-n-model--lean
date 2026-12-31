module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Base

/-! The ordinary reading has exactly the same normalization as the replacement operator, including all probe distances. -/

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


open Network.Flow (Wide)
open Network.Flow.Mark (Center centerWeight)
open Network.Flow.Slot (Gauge Room)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)

variable {κ : Type} {F : Network.Flow.Frame κ} {η : Wide}
    {o : F.Tables} {l n : ℕ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "Q₀" => u.read M ρ
local notation "x₀" => F.slice o η.width
local notation "f₀" => Network.Flow.Slot.factor o η x₀

theorem charge_at (x : ℝ) : ρ (χ x) = x^Δ := by
  rw [charge,Pair.residue_eval,Power.character_at _ _ (Smooth.base_one v) u.prepared.base]

theorem real_center (d : Spacing) : Center Q₀ d (d.val^(-Δ)) := by
  have h := u.center M ρ d
  rw [u.charge_at M,Real.inv_rpow d.property.le,← Real.rpow_neg d.property.le] at h
  exact h

theorem real_weights (hg : Gauge o η Δ) (hl : 0 < l) (hd : F.ratio.val^l = b^n) :
    Leading (Network.Flow.Mark.moment Q₀) F.ratio (F.ratio.val^α) f₀⁻¹ ∧
    ∀ k i j, f₀^(2*k) * view Q₀ (Room.far F k i) (phi ℝ j) = if i = j then 1 else 0 := by
  rw [hg.initial]
  constructor
  · have h := u.leading_ratio M ρ (u.ordinary M) _ hl hd
    rw [u.charge_at M,Real.inv_rpow F.ratio.property.le] at h
    exact h
  rw [← u.charge_at M F.ratio.val]
  exact fun k => u.probe M ρ F k (u.ordinary M)

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
