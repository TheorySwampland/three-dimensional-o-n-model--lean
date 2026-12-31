module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! Use one normalization for the stationary charge column and all
scaled reference pairs. Only the separated quotient sees the scaling law. -/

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

def scale (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (t z : MvPowerSeries (Fin r) ℝ) (x : ℝ) :=
  subst a.inverse (Power.character t (width m) x * Power.inverseRoot z)

theorem scale_pos (h : Prepared a V p t α) (hz : constantCoeff z = 1) {x : ℝ} (hx : 0 < x) :
    0 < constantCoeff (scale a t z x) := by
  rw [scale,Letter.Period.subst_constant a.centered,map_mul,
    Power.character_at _ _ (one_lt_two.trans v.wide) h.base,Power.inverseRoot_at _ hz,mul_one]
  exact Real.rpow_pos_of_pos hx _

variable (a t z)

def character (x : ℝ) := a.eval M (Power.character t (width m) x)

theorem reduce_scale (x : ℝ) :
    reduce a.drift M (scale a t z x) =
      π₀ (character a M t x) * π₀ (a.eval M (Power.inverseRoot z)) := by
  rw [← map_mul,character,← map_mul]
  exact congrArg π₀ (Letter.Period.atRoot_apply a.centered M _).symm

variable {a t z}

private theorem pair_product {J : Type} [CommRing J] {x y u v : J}
    (h : x^2 * u = v) (g : y^2 * v = 1) : (x*y)^2 * u = 1 := by
  rw [_root_.mul_pow,mul_comm (x^2),mul_assoc,h,g]

theorem reference
    {P : Cloud 2} (hP : Function.Injective P) (hz : constantCoeff z = 1)
    (he : a.eval M z = kernel a M (label V p ∘ (fun _ => 0)) (region P))
    (hs : ∀ n (l : Fin n → Fin 2) (x : Cloud n), Function.Injective x → ∀ d : Spacing,
      π₀ (character a M t d.val)^n * π₀ (kernel a M (label V p ∘ l) (region (d.val • x))) =
        π₀ (kernel a M (label V p ∘ l) (region x))) (d : Spacing) :
    Matches a M V p (d.val • P) (fun _ => 0) (fun _ => scale a t z d.val) 1 := by
  have hr := Power.normalized z (show 0 < constantCoeff z by rw [hz]; exact one_pos)
  rw [Matches,prod_const,card_univ,Fintype.card_fin,reduce_scale,map_one]
  refine pair_product (J := Letter.Period.Separated.Quotient a.drift M) (hs 2 (fun _ => 0) P hP d) ?_
  rw [← he,← map_pow π₀,← map_mul π₀,← map_pow (a.eval M),← map_mul (a.eval M),hr,
    map_one,map_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
