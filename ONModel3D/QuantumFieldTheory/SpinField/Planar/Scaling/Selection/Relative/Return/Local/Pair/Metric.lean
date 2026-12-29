module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Swap

/-! An axis form on the arc-separated quotient. Averaging the two
orientations preserves the calibration and the step at every order. -/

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
open UniqueCFT.Rigidity.Arc (QuotientRing)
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

open Letter.Period.Separated (project residue_project)

local notation "Ring" => Letter.Period.Separated.Quotient a.drift M
local notation "ε" => Letter.Period.Separated.residue a.experiment.zero

def observed (u : Site) : Matrix (Fin r) (Fin r) Ring :=
  (gram p a M w u).map (project a.drift M)

theorem observed_swap {u : Site} (hu : u ≠ 0) :
    observed p a M w (-u) = (observed p a M w u)ᵀ := by
  rw [observed,observed,gram_swap a M p w hu,Matrix.transpose_map]

theorem observed_origin (h : Plane.Vertex.Joint Q) :
    (observed p a M w axisSite).map ε = 1 := by
  ext i j
  rw [observed,Matrix.map_apply,Matrix.map_apply,residue_project]
  exact congrFun (congrFun (gram_origin p a M w h) i) j

theorem observed_dilation (hi : Letter.Packet.Field.Low.Inner v) {u : Site} (hu : u ≠ 0) :
    let U := 1 + a.measured M w.increment
    ((width m:ℝ)^6) • observed p a M w (width m • u) = Uᵀ * observed p a M w u * U := by
  intro U
  have h := congrArg (fun X : Matrix (Fin r) (Fin r) B => X.map (project a.drift M))
    (gram_dilation p a M w hi hu)
  rw [Matrix.map_smul _ _ (map_smul (project a.drift M) _),Matrix.map_mul,
    Matrix.map_mul,Matrix.transpose_map] at h
  have hf : (neutralTransfer a M w).map (project a.drift M) = U := by
    ext i j
    change project a.drift M ((1 : Matrix (Fin r) (Fin r) B) i j +
      a.eval M (w.increment i j)) = (1 : Matrix (Fin r) (Fin r) Ring) i j +
        project a.drift M (a.eval M (w.increment i j))
    rw [map_add,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  rw [hf] at h
  exact h

def form : Matrix (Fin r) (Fin r) Ring :=
  (1/2:ℝ) • (observed p a M w axisSite + observed p a M w (-axisSite))

theorem form_symmetric : (form p a M w)ᵀ = form p a M w := by
  rw [form,observed_swap p a M w axis_ne,Matrix.transpose_smul,
    Matrix.transpose_add,Matrix.transpose_transpose,add_comm]

theorem form_origin (h : Plane.Vertex.Joint Q) :
    (form p a M w).map ε = 1 := by
  rw [form,observed_swap p a M w axis_ne,
    Matrix.map_smul _ _ (map_smul (Letter.Period.Separated.residue a.experiment.zero) _)]
  have e := observed_origin p a M w h
  let f : Ring →ₐ[ℝ] ℝ := ε
  have hm (G H : Matrix (Fin r) (Fin r) Ring) : (G+H).map f = G.map f + H.map f := by
    ext i j
    exact f.map_add _ _
  rw [hm,Matrix.transpose_map,e,Matrix.transpose_one,← two_smul ℝ,smul_smul]
  norm_num

private theorem transpose_balance {E : Type} [CommRing E] {H D : Matrix (Fin r) (Fin r) E}
    (h : H * D = Dᵀ * H) : Hᵀ * D = Dᵀ * Hᵀ := by
  have h' := congrArg Matrix.transpose h.symm
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul] at h'
  exact h'

set_option maxHeartbeats 400000 in
theorem form_transport (h :
    observed p a M w axisSite * a.measured M w.increment =
      (a.measured M w.increment)ᵀ * observed p a M w axisSite) :
    form p a M w * a.measured M w.increment =
      (a.measured M w.increment)ᵀ * form p a M w := by
  have h' := transpose_balance (E := Ring)
    (H := observed p a M w axisSite) (D := a.measured M w.increment) h
  rw [form,observed_swap p a M w axis_ne,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,h,h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
