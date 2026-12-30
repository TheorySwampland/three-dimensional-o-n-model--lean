module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Resolve

/-! The joint reading of a cluster and one centered insertion depends only on the
centered part of the cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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

open Meet.Restart.Layer (shift_unit unitTest)
open Pair (multiplySeries)
open Smooth (Available Family)
open Product (indices groupedSeries representative stage joint)

local notation "e₀" => (embed (unitTest v.estimates) : Test)

variable {q : ℕ}

private theorem joint_two (u t : Site) (x y : Test) : joint a M ![x,y] ![u,t] =
    a.eval M (reading s.dynamics.Q (blend (linear (S u) x) (linear (S t) y))) := by
  change a.eval M (reading s.dynamics.Q (Product.groupedSeries s (Product.indices 2)
    ![x,y] ![u,t])) = _
  rw [show Product.indices 2 = [0,1] by decide,Product.groupedSeries_cons,Product.groupedSeries_cons]
  change a.eval M (reading s.dynamics.Q (blend (linear (S u) x) (blend (linear (S t) y) e₀))) = _
  rw [show blend (linear (S t) y) e₀ = linear (S t) y from LocalTest.blend_unit _ v.estimates]

private theorem joint_center (u t : Site) (x y : Test) (hy : a.eval M (reading s.dynamics.Q y) = 0) :
    joint a M ![x-reading s.dynamics.Q x • e₀,y] ![u,t] = joint a M ![x,y] ![u,t] := by
  have hu : linear (S u) e₀ = e₀ := by rw [linear_embed,shift_unit]
  have hb (z : Test) : blend e₀ z = z := by
    rw [LocalTest.blend_comm]
    exact LocalTest.blend_unit z v.estimates
  have he : a.eval M (reading s.dynamics.Q (blend (linear (S t) y) e₀)) = 0 := by
    rw [LocalTest.blend_comm,hb,reading_translate,hy]
  rw [joint_two,joint_two,map_sub,map_smul,hu,LocalTest.blend_comm _ (linear (S t) y),
    LocalTest.blend_comm _ (linear (S t) y),← Pair.multiplySeries_apply,map_sub,map_smul,
    Pair.multiplySeries_apply,Pair.multiplySeries_apply,map_sub,map_smul,smul_eq_mul,map_sub,map_mul,he,
    mul_zero,sub_zero]

theorem walk_reading (u : Site) (l : ℕ) (x : Test) :
    a.eval M (reading s.dynamics.Q (representative a M (Band.Path.walk s u l x))) =
      a.eval M (reading s.dynamics.Q x) := by
  have hp (k : ℕ) (y : Test) : a.eval M (reading s.dynamics.Q (((posterior s)^k) y)) =
      a.eval M (reading s.dynamics.Q y) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' (posterior s) k,mul_apply_eq_comp,← ih]
      exact (Letter.Period.packet_stationary_read s a M _).symm
  refine ((Product.representative_agrees a M _).scalar (reading s.dynamics.Q)).trans ?_
  rw [Band.Path.walk,hp,reading_translate]

/-- An insertion in front of a cluster at the origin. -/
theorem joint_front (x : Test) (F : Fin q → Test) (z : Site) (w : Fin q → Site) :
    joint a M (Fin.cons x F : Fin (q+1) → Test) (Fin.cons z w) =
      joint a M ![groupedSeries s (indices q) F w,x] ![0,z] := by
  have h₀ (y : Test) : linear (S 0) y = y := by
    apply Series.ext
    intro d
    rw [term_linear,Meet.Restart.Layer.shiftMap_zero,one_apply_eq_self]
  rw [joint_two,h₀,LocalTest.blend_comm,joint,Product.observation,Smooth.indices_succ,
    Product.groupedSeries_cons,Product.grouped_map]
  rfl

theorem joint_raw (x : Test) (F : Fin q → Test) (z : Site) (w : Fin q → Site) :
    joint a M (Fin.cons x F : Fin (q+1) → Test) (Fin.cons z w) =
      a.eval M (Pair.raw s z (groupedSeries s (indices q) F w) x) := by
  rw [Pair.raw_apply,LocalTest.blend_comm,joint,Product.observation,Smooth.indices_succ,
    Product.groupedSeries_cons,Product.grouped_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
