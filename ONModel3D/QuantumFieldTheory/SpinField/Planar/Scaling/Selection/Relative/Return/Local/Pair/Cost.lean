module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import UniqueCFT.Analysis.Rigidity.Arc.Banach
import Mathlib.Tactic.Positivity

/-! The finite matrix of posterior errors decays faster than every
power of the lattice separation. The estimate holds for arbitrary
real coordinates on the same stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing inducedGroup inducedSpace inducedComplete)
open Module MvPowerSeries Finset
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d) (w : Level s he e)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v d) (EnergyIndex v e) B

theorem error_coordinate (L : Dual ℝ Table) (k : ℕ) :
    Summable (fun u : Site => (1+‖u‖)^k * L (error z w a M u)) := by
  have hs := summable_sum (s := (univ : Finset (EnergyIndex v d))) fun i _ =>
    summable_sum (s := (univ : Finset (EnergyIndex v e))) fun j _ =>
      split_coordinate s a M (z.column i) (w.column j)
        (L.comp (Matrix.singleLinearMap ℝ i j)) k
  refine hs.congr fun u => ?_
  conv_rhs => rw [Matrix.matrix_eq_sum_single (error z w a M u)]
  simp only [map_sum,mul_sum,LinearMap.comp_apply,Matrix.singleLinearMap_apply]
  rfl

theorem error_cost (k : ℕ) :
    let _ := Letter.Scalar.finite_ring a.drift M
    let _ := inducedGroup Table
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Site, (1+‖u‖)^k * ‖error z w a M u‖ ≤ C := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  let _ := inducedSpace Table
  let E := error z w a M
  let b := Module.finBasis ℝ Table
  let q (i) (u : Site) := ‖(1+‖u‖)^k * b.coord i (E u)‖ * ‖b i‖
  have hs (i) : Summable (q i) :=
    (error_coordinate z w a M (b.coord i) k).norm.mul_right _
  have hn (i) (u : Site) : 0 ≤ q i u := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨∑ i, ∑' u, q i u,sum_nonneg fun i _ => tsum_nonneg (hn i),fun u => ?_⟩
  calc
    _ = (1+‖u‖)^k * ‖∑ i, (b.repr (E u)) i • b i‖ := by rw [b.sum_repr]
    _ ≤ (1+‖u‖)^k * ∑ i, ‖(b.repr (E u)) i • b i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ ((hs i).le_tsum u (fun y _ => hn i y))
      unfold q
      rw [norm_smul,norm_mul,Real.norm_of_nonneg (show 0 ≤ (1+‖u‖)^k by positivity),mul_assoc]
      exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
