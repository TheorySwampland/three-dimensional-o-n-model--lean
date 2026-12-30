module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Scalar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Even

/-! Internal signs on the inputs determine the parity of every
low output of a separated cluster. -/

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
local notation "I" => EnergyIndex v 3 e
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

open Smooth (localProduct)

theorem output_grid (he : e ≤ 3) (i : I) (g : Group3) (hg : g.1 = 1)
    (P P' : Fin q → Label s) (t : Fin q → B)
    (ht : ∀ i n, Scaled a M (t i) (turn v r g ((P i).input n)) ((P' i).input n))
    (n : ℕ) (z : Mesh q) :
    ∑ j : I, rotate a M V e g i j * output a M V j P n z =
      (∏ l, t l) * output a M V i P' n z := by
  simp only [rotate,Matrix.of_apply,output]
  rw [← turn_entry a M g V he,Selection.Return.Local.Response.turn_iterate]
  exact turn_product a M g hg P P' t ht n z
    (((V.dual e).row i).comp ((Selection.Return.Local.posterior s)^n))

theorem output_turn (h : Available s) (he : e ≤ 3) (g : Group3) (hg : g.1 = 1)
    (P P' : Fin q → Label s) (t : Fin q → B)
    (ht : ∀ i n, Scaled a M (t i) (turn v r g ((P i).input n)) ((P' i).input n))
    {x : Cloud q} (hx : Function.Injective x) :
    (rotate a M V e g).mulVec (fun j => outputKernel a M V j P (region x)) =
      (∏ i, t i) • (fun j => outputKernel a M V j P' (region x)) := by
  funext i
  change ∑ j : I, rotate a M V e g i j * outputKernel a M V j P (region x) =
    (∏ l, t l) * outputKernel a M V i P' (region x)
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero,map_sum]
  have hs : region x ∈ separated q := hx
  have hl := tendsto_finsetSum (univ : Finset I) fun j _ =>
    Smooth.output_tendsto a M V h j P (L.comp (LinearMap.mulLeft ℝ (rotate a M V e g i j))) hs
  refine tendsto_nhds_unique hl
    ((Smooth.output_tendsto a M V h i P' (L.comp (LinearMap.mulLeft ℝ (∏ l, t l))) hs).congr
      fun n => ?_)
  exact (congrArg L (output_grid a M V he i g hg P P' t ht n (snap m n x)).symm).trans
    (map_sum L _ _)

theorem output_odd (h : Available s) (hd : Δ ≤ 3) (he : e ≤ 3)
    (k : Fin q → Fin 2) (hq : Odd q) {x : Cloud q} (hx : Function.Injective x) :
    let y := fun j : I => outputKernel a M V j (label V p ∘ k) (region x)
    (rotate a M V e halfTurn).mulVec y = -y := by
  let P := label V p ∘ k
  have ht (i : Fin q) (n : ℕ) :
      Scaled a M (-1) (turn v r halfTurn ((P i).input n)) ((P i).input n) :=
    turn_input a M V p h hd halfTurn (k i) (k i) (-1) (by rw [rotate_odd a M V p hd,neg_one_smul]) n
  have hs := output_turn a M V h he halfTurn rfl P P (fun _ => -1) ht hx
  have hpow : (-1:B)^q = -1 := by
    have he := congrArg (algebraMap ℝ B) (show (-1:ℝ)^q = -1 from hq.neg_one_pow)
    simpa only [map_pow,map_neg,map_one] using he
  rw [prod_const,card_univ,Fintype.card_fin,hpow,neg_one_smul] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
