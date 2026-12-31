module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Propagation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! The actual initial marginal of the stationary law is strictly
positive. Pulling the report channel through this law gives positive
joint and single report masses on precisely the same panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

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


open Signal (Mark)
open Profile (Panel)
variable (Y : Signal.Mark → ℕ × Finset Site) (f : Fin 2 → A → ℝ) (w : List Signal.Mark)
theorem scalar_origin {S : Finset Site} (g : (↥S → A) → ℝ) :
    constantCoeff (Profile.scalar (Seed.source a) g) = Meet.Mixing.mean v.q S g := by
  rw [Profile.scalar,map_sum,Meet.Mixing.mean]
  refine sum_congr rfl fun x _ => ?_
  change constantCoeff (C (g x) * subst a.inverse
    (Letter.Center.Test.words v.estimates s.dynamics.Q ⟨S,x⟩)) = _
  rw [map_mul,constantCoeff_C,Letter.Period.subst_constant a.centered,
    Letter.Center.Test.origin v.estimates s.dynamics.law.initial,mul_comm]
  rfl

theorem positive {S : Finset Site} {g : (↥S → A) → ℝ} (hg : ∀ x, 0 < g x) :
    0 < constantCoeff (Profile.scalar (Seed.source a) g) := by
  rw [scalar_origin,Meet.Mixing.mean]
  exact sum_pos (fun x _ => mul_pos (Meet.Reading.Reverse.positive v.fixed S x) (hg x))
    univ_nonempty

theorem reports :
    let T := panel v.K Y f w
    (∀ o ∈ T.atoms, 0 < T.mass (Seed.source a) (T.joint o)) ∧
      ∀ o i, 0 < T.mass (Seed.source a) (T.marginal o i) :=
  ⟨fun o _ => positive a (joint_pos v.K Y w o),
    fun o i => positive a (margin_pos v.K Y w o i)⟩

theorem conserved :
    let T := panel v.K Y f w
    ∑ o ∈ T.atoms, T.mass (Seed.source a) (T.joint o) = 1 := by
  change ∑ o, constantCoeff (Profile.scalar (Seed.source a) (joint v.K Y w o)) = 1
  simp only [scalar_origin,Meet.Mixing.mean]
  rw [sum_comm]
  simp only [← mul_sum,joint_sum,mul_one]
  exact (Meet.Erase.marginal v.fixed (sites v.K Y w)).total

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
