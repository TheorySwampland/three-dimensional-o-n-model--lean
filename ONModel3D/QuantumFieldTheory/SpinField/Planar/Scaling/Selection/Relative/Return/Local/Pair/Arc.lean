module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Law

/-! All complex arcs read the same neutral axis table. Its first
variation has nilpotence degree bounded by the order of the arc. -/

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
def jetRead : B →ₐ[ℝ] Jet ℂ n := (realForm n).val.comp ψ

def arcTable (u : Site) : Matrix (Fin r) (Fin r) J :=
  (gram p a M w u).map (jetRead a M ψ)

def arcIncrement : Matrix (Fin r) (Fin r) J :=
  ((a.eval M).toRingHom.mapMatrix w.increment).map (jetRead a M ψ)

theorem arc_observed (u : Site) :
    (along hn ψ).mapMatrix (observed p a M w u) = arcTable p a M w ψ u := rfl

theorem arc_measured :
    (along hn ψ).mapMatrix (a.measured M w.increment) = arcIncrement a M w ψ := rfl

theorem arc_table_origin (h : Plane.Vertex.Joint Q) :
    (arcTable p a M w ψ axisSite).map (Jet.constant ℂ n) = 1 := by
  ext i j
  change Jet.constant ℂ n (ψ (gram p a M w axisSite i j)).val =
    (1 : Matrix (Fin r) (Fin r) ℂ) i j
  have h₀ : τ (gram p a M w axisSite i j) = (1 : Matrix (Fin r) (Fin r) ℝ) i j :=
    congrFun (congrFun (gram_origin p a M w h) i) j
  rw [Letter.Period.constant_project a.experiment.zero,h₀,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem arc_increment_zero (i j : Fin r) :
    Jet.constant ℂ n (arcIncrement a M w ψ i j) = 0 := by
  change Jet.constant ℂ n (ψ (a.eval M (w.increment i j))).val = 0
  rw [Letter.Period.constant_project a.experiment.zero,residue_eval,w.zero,Complex.ofReal_zero]

theorem arc_infinitesimal :
    Infinitesimal (arcIncrement a M w ψ).mulVecLin := by
  intro x i
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_mul,arc_increment_zero,zero_mul]

def arcStep : Operator (Fin r) n := 1 + (arcIncrement a M w ψ).mulVecLin

theorem arc_nilpotent : (arcStep a M w ψ - 1)^(n+1) = 0 := by
  rw [arcStep,add_sub_cancel_left]
  exact Letter.Period.nilpotent (arc_infinitesimal a M w ψ)

theorem arc_step_unit (i : Fin r) :
    arcStep a M w ψ (Letter.Axis.unit i) =
      Letter.Axis.unit i + (arcIncrement a M w ψ).col i := by
  rw [arcStep,LinearMap.add_apply,one_apply_eq_self,Matrix.mulVecLin_apply,
    Letter.Axis.unit,Matrix.mulVec_single_one]

theorem arc_dilation (hi : Letter.Packet.Field.Low.Inner v) {u : Site} (hu : u ≠ 0) :
    let U := 1 + arcIncrement a M w ψ
    ((width m:ℝ)^6) • arcTable p a M w ψ (width m • u) = Uᵀ * arcTable p a M w ψ u * U := by
  intro U
  have h := congrArg (fun X : Matrix (Fin r) (Fin r) B => X.map (jetRead a M ψ))
    (gram_dilation p a M w hi hu)
  rw [Matrix.map_smul _ _ (map_smul (jetRead a M ψ) _),Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map] at h
  have hf : (neutralTransfer a M w).map (jetRead a M ψ) = U := by
    ext i j
    change (jetRead a M ψ) ((1 : Matrix (Fin r) (Fin r) B) i j + a.eval M (w.increment i j)) =
      (1 : Matrix (Fin r) (Fin r) J) i j + (jetRead a M ψ) (a.eval M (w.increment i j))
    rw [map_add,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  rw [hf] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
