module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Arc

/-! The finite neutral pair reports on an arc converge against every
complex jet functional, including pairs of nonconstant labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap average)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet realForm inducedGroup inducedSpace)
open Terminal (Column Operator Infinitesimal)
open Letter.Period.Separated (along)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    {z : Level s he 3} (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Letter.Period.Neutral s)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v 3) (EnergyIndex v 3) B

local notation "τ" => residue a.drift M a.experiment.zero

variable {n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

local notation "J" => Jet ℂ n


open Letter.Axis (pair)

def report (u : Site) (k : ℕ) : Matrix (Fin r) (Fin r) J :=
  (pull p a M w (atDepth z z a M u k)).map (jetRead a M ψ)

private def labelPair (x y : Column (Fin r) n) : Table →ₗ[ℝ] J where
  toFun H := pair ((pull p a M w H).map (jetRead a M ψ)) x y
  map_add' H G := by
    change (∑ i, ∑ j, x i * y j * jetRead a M ψ (pull p a M w (H+G) i j)) =
      (∑ i, ∑ j, x i * y j * jetRead a M ψ (pull p a M w H i j)) +
      (∑ i, ∑ j, x i * y j * jetRead a M ψ (pull p a M w G i j))
    simp only [map_add,Matrix.add_apply,mul_add,sum_add_distrib]
  map_smul' c H := by
    change (∑ i, ∑ j, x i * y j * jetRead a M ψ (pull p a M w (c • H) i j)) =
      c • (∑ i, ∑ j, x i * y j * jetRead a M ψ (pull p a M w H i j))
    simp only [map_smul,Matrix.smul_apply,mul_smul_comm,Finset.smul_sum]

theorem report_limit {u : Site} (hu : u ≠ 0)
    (x y : Column (Fin r) n) (L : Dual ℂ J) :
    Tendsto (fun k => L (pair (report p a M w ψ u k) x y)) atTop
      (𝓝 (L (pair (arcTable p a M w ψ u) x y))) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  let _ := inducedSpace Table
  let C := (L.restrictScalars ℝ).comp (labelPair p a M w ψ x y)
  exact (C.continuous_of_finiteDimensional.tendsto _).comp (converges z z a M hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
