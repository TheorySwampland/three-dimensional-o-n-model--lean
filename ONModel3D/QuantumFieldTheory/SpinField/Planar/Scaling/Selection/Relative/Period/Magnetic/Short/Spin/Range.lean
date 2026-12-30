module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Lift

/-! Every odd output below the spectral gap lies in the span of the
two magnetic columns, over the whole stationary algebra. -/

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

def oddPart (e : ℝ) : Matrix (EnergyIndex v 3 e) (EnergyIndex v 3 e) B :=
  (1/2:ℝ) • (1 - rotate a M V e halfTurn)

theorem odd_fixed {x : I → B} (h : (rotate a M V e halfTurn).mulVec x = -x) :
    (oddPart a M V e).mulVec x = x := by
  rw [oddPart,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,h,sub_neg_eq_add,
    ← two_smul ℝ x,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

variable (hf : Full (normalizedKernel Q) Δ) (hg : cut Q Δ α ≤ cut Q Δ Δ)
include hf hg

private theorem expansion (he : e ≤ α) (j : I) :
    ∃ c : Fin 2 → ℝ, ∀ i : I, ρ (oddPart a M V e i j) = ∑ k, c k * pairing v k i.val := by
  let x := term 0 ((V.layer e).column j)
  let y := x - v.U.onTest v.fixed halfTurn x
  refine ⟨fun k => (1/2:ℝ)*read v k y,fun i => ?_⟩
  have hδ : energyReadings v 3 x i = if i = j then 1 else 0 := by
    have h := (V.dual e).base i ((V.layer e).column j)
    rw [(V.dual e).exact_column] at h
    by_cases h₀ : i = j
    · rw [ite_eq_left h₀,map_one] at h
      rw [ite_eq_left h₀]
      exact h.symm
    rw [ite_eq_right h₀,map_zero] at h
    rw [ite_eq_right h₀]
    exact h.symm
  have hZ : ρ (oddPart a M V e i j) = (1/2:ℝ)*energyReadings v 3 y i := by
    rw [oddPart,Matrix.smul_apply,Matrix.sub_apply,map_smul,map_sub,smul_eq_mul,Matrix.one_apply,
      rotate,Matrix.of_apply,turnMatrix,Band.Spectrum.entry,Pair.residue_eval,
      (V.dual e).base,turn,term_linear]
    dsimp only [y]
    rw [map_sub,Pi.sub_apply,hδ]
    split <;> simp only [map_one,map_zero,x]
  rw [hZ,show energyReadings v 3 y i = ∑ k, read v k y * pairing v k i.val from low v hf hg he x i,
    mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem other_zero (he : e ≤ α) (hne : e ≠ Δ) {x : I → B}
    (h : (rotate a M V e halfTurn).mulVec x = -x) : x = 0 := by
  refine fixed_zero ρ (residue_nil _ _ _) (fun i j => ?_) (odd_fixed a M V h)
  obtain ⟨c,hc⟩ := expansion a M V hf hg he j
  rw [hc]
  exact sum_eq_zero fun k _ => by rw [pairing_zero v k _ (i.property.trans_ne hne),mul_zero]

theorem main_span (hd : Δ ≤ α) (hu : α ≤ 3) {x : D → B}
    (h : (rotate a M V Δ halfTurn).mulVec x = -x) :
    ∃ c : Fin 2 → B, ∀ i, x i = ∑ k, c k * vector a M V p k i := by
  let E : Matrix D (Fin 2) B := Matrix.of fun i k => vector a M V p k i
  have he : oddPart a M V Δ * E = E := by
    ext i k
    exact congrFun (odd_fixed a M V (rotate_odd a M V p (hd.trans hu) k)) i
  have hc (j : D) : ∃ c : Fin 2 → ℝ, ∀ i : D, ρ (oddPart a M V Δ i j) = ∑ k, c k * ρ (E i k) := by
    obtain ⟨c,hc⟩ := expansion a M V hf hg hd j
    exact ⟨c,fun i => by simp only [E,Matrix.of_apply,vector_origin a M V p hf,hc]⟩
  obtain ⟨c,hc⟩ := fixed_span ρ (residue_nil _ _ _) he hc (odd_fixed a M V h)
  refine ⟨c,fun i => (congrFun hc i).trans ?_⟩
  change ∑ k, vector a M V p k i * c k = _
  exact sum_congr rfl fun k _ => mul_comm (vector a M V p k i) (c k)

omit hg in
theorem vector_unit (hd : Δ ≤ 3) (k : Fin 2) : ∃ i : D, IsUnit (vector a M V p k i) := by
  apply unit_entry ρ (residue_nil _ _ _)
  simp only [vector_origin a M V p hf,gram v hd,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
