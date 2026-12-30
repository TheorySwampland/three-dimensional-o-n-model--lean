module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Range

/-! The posterior acts by one scalar on the odd doublet. Rotation of
the test can be done before or after the step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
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

open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Recovery.Letter.Restart.Symmetry (Group3)
open Band (EnergyIndex energyReadings cut)
open Smooth (turn turnMatrix turn_entry)

variable (V : Spectrum s 3) (p : Seed v) {α e : ℝ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

theorem transfer_coord (e : ℝ) (x : Test) :
    transfer a M V e (coord a M V e x) =
      coord a M V e (Selection.Return.Local.posterior s x) := by
  funext i
  rw [transfer_apply]
  exact (V.motion a M i x).symm

theorem rotate_transfer (hd : Δ ≤ 3) (g : Group3) (k : Fin 2) :
    (rotate a M V Δ g).mulVec (transfer a M V Δ (vector a M V p k)) =
      transfer a M V Δ ((rotate a M V Δ g).mulVec (vector a M V p k)) := by
  change (rotate a M V Δ g).mulVec (transfer a M V Δ (coord a M V Δ (embed (p.test k)))) =
    transfer a M V Δ ((rotate a M V Δ g).mulVec (coord a M V Δ (embed (p.test k))))
  rw [transfer_coord,rotate_coord a M V hd,rotate_coord a M V hd,transfer_coord,Smooth.turn_posterior]

private theorem single {J I : Type} [CommRing J] [Algebra ℝ J] [Fintype I]
    {T : Matrix I I J} {x y z : I → J} (hx : T.mulVec x = -x)
    (hy : T.mulVec y = -y) (hz : T.mulVec z = z) {c d : J}
    (hc : x = c • y + d • z) : x = c • y := by
  have h : -(c • y) + d • z = -(c • y) + -(d • z) := by
    rw [hc,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hy,hz,smul_neg,neg_add] at hx
    exact hx
  have hs := add_left_cancel h
  have h₂ : (2:ℝ) • (d • z) = 0 := by
    rw [two_smul]
    exact (congrArg (fun y => y + d • z) hs).trans (neg_add_cancel _)
  have h₀ := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  rwa [h₀,add_zero] at hc

theorem eigen (hf : Full K Δ) (hg : cut Q Δ α ≤ cut Q Δ Δ) (hd : Δ ≤ α) (hu : α ≤ 3) :
    ∃ t : B, ρ t = b^(-Δ) ∧ ∀ k, transfer a M V Δ (vector a M V p k) = t • vector a M V p k := by
  have h₃ := hd.trans hu
  let x := transfer a M V Δ (vector a M V p 0)
  have ht : (rotate a M V Δ halfTurn).mulVec x = -x := by
    dsimp only [x]
    rw [rotate_transfer a M V p h₃,rotate_odd a M V p h₃,map_neg]
  have hr : (rotate a M V Δ reflect).mulVec x = -x := by
    dsimp only [x]
    rw [rotate_transfer a M V p h₃,rotate_negative a M V p h₃,map_neg]
  obtain ⟨c,hc⟩ := main_span a M V p hf hg hd hu ht
  have hc' : x = c 0 • vector a M V p 0 + c 1 • vector a M V p 1 := by
    funext i
    rw [hc,Fin.sum_univ_two]
    rfl
  have h₀ := single hr (rotate_negative a M V p h₃) (rotate_positive a M V p h₃) hc'
  refine ⟨c 0,?_,fun k => ?_⟩
  · obtain ⟨i,hi⟩ := vector_unit a M V p hf h₃ 0
    have he := congrArg ρ (congrFun h₀ i)
    dsimp only [x] at he
    rw [transfer_apply,map_smul,smul_eq_mul,map_add,map_sum,Pi.smul_apply,smul_eq_mul,map_mul] at he
    simp only [map_mul,Pair.residue_eval,(V.layer Δ).zero,zero_mul,sum_const_zero,add_zero] at he
    exact mul_right_cancel₀ (hi.map ρ).ne_zero he.symm
  · refine Fin.cases h₀ (fun k => ?_) k
    rw [show k.succ = (1:Fin 2) from congrArg Fin.succ (Subsingleton.elim k 0),← rotate_exchange a M V p h₃,
      ← rotate_transfer a M V p h₃,show transfer a M V Δ (vector a M V p 0) = _ from h₀,
      Matrix.mulVec_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
