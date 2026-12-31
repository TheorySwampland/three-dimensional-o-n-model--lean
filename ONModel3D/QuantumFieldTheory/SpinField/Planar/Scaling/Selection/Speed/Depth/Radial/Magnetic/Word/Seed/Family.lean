module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Translate

/-! Use the projection of the common printed functional on ordinary
families. Keeping the same translation in every leg preserves the
joint kernel even when rounding changes the absolute lattice origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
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
local notation "b" => (width m:ℝ)

variable {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}


open Letter.Period.Magnetic.Short
open Profile (reduce)
local notation "π₀" => Letter.Period.Separated.project a.drift M
variable {a} {z : MvPowerSeries (Fin r) ℝ}

open Network.Flow (Family Item)
open Network.Flow.Mark (Space Leg)
open Letter.Period.Magnetic.Short
variable {L : Space (MvPowerSeries (Fin r) ℝ) →ₗ[MvPowerSeries (Fin r) ℝ]
  MvPowerSeries (Fin r) ℝ}

def Projects (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (V : Spectrum s 3) (p : Letter.Period.Magnetic.Short.Spin.Seed v)
    (t z : MvPowerSeries (Fin r) ℝ) (L : Space R →ₗ[R] R) :=
  ∀ w : Family, reduce a.drift M (Network.Flow.Mark.moment L w) =
    Free.value a M (Letter.Period.Separated.project a.drift M) (label V p)
      (character a M t) (Letter.Period.Separated.project a.drift M (a.eval M (Power.inverseRoot z))) w

private theorem arrange {J : Type} [CommRing J] (x y z : J) : x*y*z = y*(x*z) := by
  rw [mul_assoc,mul_left_comm]

theorem family (h : Prepared a V p t α) (hL : Projects a M V p t z L)
    (w : Family) {x : Cloud w.1} (hx : Function.Injective x)
    {δ : Fin 3 → ℝ} (hd : ∀ i, locations w i = δ + x i) :
    Matches a M V p x (fun i => (w.2 i).pin.2.2) (fun i => scale a t z (w.2 i).first)
      (Network.Flow.Mark.moment L w) := by
  have hi : Function.Injective (locations w) := by
    intro i j he
    rw [hd,hd] at he
    exact hx (add_left_cancel he)
  have he : region (locations w) = Smooth.translateReal δ (region x) := by
    funext i
    exact congrFun (hd i.1) i.2
  rw [Matches,hL w,Free.value,ite_eq_left hi,moment,he,Smooth.kernel_translateReal a M
    h.available _ _ (show region x ∈ separated _ from hx),units]
  simp only [reduce_scale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,map_mul,map_prod]
  exact arrange (J := Letter.Period.Separated.Quotient a.drift M) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
