module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Action

/-! The physical seed intertwines the template action with each projected moment, for the full signed cubic group. -/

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


open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Flow.Mark (word_induction)

theorem acted_word (J : Type) [CommRing J] [Algebra ℝ J] (g : Group3) (w : Family) :
    Network.Flow.Mark.Group.action J g (word J w) = factor J g.2 w • word J (acted g w) := by
  rw [Network.Flow.Mark.word,map_prod]
  simp only [Network.Flow.Mark.Group.action_token,Network.Flow.Mark.Group.letter]
  rw [Finset.prod_smul]
  rfl

theorem cubic (hc : u.seed.Cubic) (g : Group3) (x : Space J) :
    H (Network.Flow.Mark.Group.action J g x) = H x := by
  induction x using word_induction with
  | h w _ =>
    rw [acted_word,map_smul,smul_eq_mul]
    change factor J g.2 w * Network.Flow.Mark.moment H (acted g w) = Network.Flow.Mark.moment H w
    rw [read,functional_word,functional_word]
    exact (u.acted_value M φ hc g w).symm
  | ha x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | hs r x hx => rw [map_smul,map_smul,map_smul,hx]

local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M

theorem jet_cubic (hc : u.seed.Cubic) (g : Group3) (x : Space Q₀) :
    u.jet M (Network.Flow.Mark.Group.action Q₀ g x) = u.jet M x := by
  have h := u.cubic (J := Q₀) M (Letter.Period.Separated.project a.drift M) hc g x
  exact h

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
