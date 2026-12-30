module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Motion
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! A single formal eigenvalue works for every stationary truncation. -/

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

def eigenvalue (i : D) : R :=
  (V.dual Δ).row i (Selection.Return.Local.posterior s (embed (p.test 0))) *
    ((V.dual Δ).row i (embed (p.test 0)))⁻¹

theorem scalar (hf : Full K Δ) (hg : cut Q Δ α ≤ cut Q Δ Δ) (hd : Δ ≤ α) (hu : α ≤ 3) :
    ∃ t : R, constantCoeff t = b^(-Δ) ∧
      ∀ n k, transfer a n V Δ (vector a n V p k) = (a.eval n t) • vector a n V p k := by
  obtain ⟨i,hi⟩ := vector_unit a 0 V p hf (hd.trans hu) 0
  let d : R := (V.dual Δ).row i (embed (p.test 0))
  have h₀ : constantCoeff d ≠ 0 := by
    rw [← Pair.residue_eval a 0]
    exact (hi.map (residue a.drift 0 a.experiment.zero)).ne_zero
  have hall (n) :
      residue a.drift n a.experiment.zero (a.eval n (eigenvalue V p i)) = b^(-Δ) ∧
        ∀ k, transfer a n V Δ (vector a n V p k) =
          a.eval n (eigenvalue V p i) • vector a n V p k := by
    obtain ⟨t,ht,hk⟩ := eigen a n V p hf hg hd hu
    have he : a.eval n (eigenvalue V p i) = t := by
      have h := hk 0
      change transfer a n V Δ (coord a n V Δ (embed (p.test 0))) = t • vector a n V p 0 at h
      rw [transfer_coord] at h
      have hh : a.eval n ((V.dual Δ).row i
          (Selection.Return.Local.posterior s (embed (p.test 0)))) = t * a.eval n d := congrFun h i
      rw [eigenvalue,map_mul,hh,mul_assoc,← map_mul,MvPowerSeries.mul_inv_cancel _ h₀,map_one,mul_one]
    rw [he]
    exact ⟨ht,hk⟩
  refine ⟨eigenvalue V p i,?_,fun n => (hall n).2⟩
  rw [← Pair.residue_eval a 0]
  exact (hall 0).1

theorem advance_column (P : Label s) (e : ℝ) :
    column a M V e P.advance = transfer a M V e (column a M V e P) := by
  have hm : Selection.Return.Local.posterior s (P.input 0) = P.advance.input 0 := by
    rw [← P.advance_input 0]
    exact P.advance.frame.normalized_step 0 _
  change coord a M V e (P.advance.input 0) = transfer a M V e (coord a M V e (P.input 0))
  rw [transfer_coord,hm]

private theorem expand (h : Available s) (P : Label s) (hP : P.energy ≤ 3) (n : ℕ) (L : Test →ₗ[R] R) :
    a.eval M (L (P.input n)) =
      ∑ i, column a M V P.energy P i * a.eval M (L ((columnLabel V P.energy i).input n)) := by
  rw [(Smooth.label_expand a M h V P hP n).scalar L,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,map_mul,(Product.exists_section a M).choose_spec]
    rfl

theorem advances (h : Available s) (hd : Δ ≤ 3) (t : B) (k : Fin 2)
    (ht : transfer a M V Δ (vector a M V p k) = t • vector a M V p k) :
    Advances a M t (label V p k) := by
  intro n L
  rw [expand a M V h _ (show Δ ≤ 3 from hd),expand a M V h _ (show Δ ≤ 3 from hd),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change column a M V Δ (label V p k).advance i * _ =
    t * (column a M V Δ (label V p k) i * _)
  rw [advance_column,column_label,ht]
  exact mul_assoc t (vector a M V p k i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
