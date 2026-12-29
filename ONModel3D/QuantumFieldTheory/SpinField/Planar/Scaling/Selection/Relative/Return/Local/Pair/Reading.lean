module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame

/-! The cost of splitting the two inputs is summable with arbitrary
polynomial weight after applying the actual formal law or any real
coordinate of its stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading.Orbit.Insertion.Variation (covariance)
open Meet.Restart.Layer (shiftMap)
open Letter.Packet.Field
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open UniqueCFT.Rigidity.Arc (QuotientRing read_box)
open Module MvPowerSeries Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "T" => s.dynamics.T s.dynamics.potential

private theorem ordinary (f g : regular v.fixed) (d e : Fin r →₀ ℕ) (k : ℕ) :
    Summable (fun u : Site => (1+‖u‖)^k *
      term e s.dynamics.Q (covariance T f (S u g) d)) := by
  obtain ⟨l,p,hp,C,_,h⟩ := Letter.Period.Local.Control.coefficient s e
  refine ((weighted s f g d k l p hp).mul_right C).of_norm_bounded fun u => ?_
  rw [norm_mul,Real.norm_of_nonneg (by positivity),mul_assoc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem split_summable (F G : Test) (d : Fin r →₀ ℕ) (k : ℕ) :
    Summable (fun u : Site => (1+‖u‖)^k *
      coeff d (reading s.dynamics.Q (splitError s F G u))) := by
  simp only [reading,value_coeff,split_term,map_sum,mul_sum]
  refine summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c _ => ?_
  exact ordinary s _ _ _ _ _

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

theorem split_coordinate (F G : Test) (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (k : ℕ) :
    Summable (fun u : Site => (1+‖u‖)^k *
      L (a.eval M (reading s.dynamics.Q (splitError s F G u)))) := by
  have hb (u : Site) := read_box (a.eval M) (a.eval_tail M)
    (reading s.dynamics.Q (splitError s F G u))
  simp only [hb,map_sum,mul_sum]
  refine summable_sum fun d _ => ?_
  let b := L (∏ i, a.eval M (X i) ^ d i)
  refine ((split_summable s F G d k).mul_right b).congr fun u => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
