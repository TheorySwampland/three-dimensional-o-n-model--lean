module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Vacuum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The half turn kills a neutral insertion against an odd number of magnetic legs. This includes the one-leg response and the zero test at a single magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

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




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Letter.Period.Magnetic.Short.Spin (kernel_turn turn_input rotate_odd)
open Smooth (turn)
open Letter.Period.Magnetic.Short (Scaled)
open QFTInfra.Foundation (radius)

set_option maxHeartbeats 700000 in
theorem odd_kernel (hd : Δ ≤ 3) (k : Fin q → Fin 2) (hq : Odd q)
    {x : Cloud (q+1)} (hx : Function.Injective x) (j : Fin r) :
    kernel a M (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k) : Fin (q+1) → Label s)
      (region x) = 0 := by
  let P : Fin (q+1) → Label s := Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ k)
  let t : Fin (q+1) → B := Fin.cons 1 (fun _ => -1)
  have ht (i) (l) : Scaled a M (t i) (turn v r halfTurn ((P i).input l)) ((P i).input l) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · intro H
      change _ = 1 * _
      rw [one_mul]
      exact (Smooth.turn_neutral a M halfTurn p w U.prepared.available l j).scalar H
    exact turn_input a M U.spectrum U.seed U.prepared.available hd halfTurn (k i) (k i) (-1)
      (by rw [rotate_odd a M U.spectrum U.seed hd,neg_one_smul]) l
  have h := kernel_turn a M U.prepared.available halfTurn rfl P P t ht hx
  have hm : (∏ i, t i) = -1 := by
    have he := congrArg (algebraMap ℝ B) (show (-1:ℝ)^q = -1 from hq.neg_one_pow)
    simp only [map_pow,map_neg,map_one] at he
    simp only [t,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,
      Fintype.card_fin,one_mul,he]
  rw [hm] at h
  have hh := h.trans (neg_one_mul (kernel a M P (region x)))
  have hz : (2:ℝ) • kernel a M P (region x) = 0 := by
    rw [two_smul]
    exact (congrArg (fun z => z + kernel a M P (region x)) hh).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

set_option maxHeartbeats 800000 in
theorem odd_density (hd : Δ ≤ 3) {O : Family} (ho : Interior O) (hq : Odd O.1) (y : Vector)
    (hy : ∀ i, locations O i ≠ y) : density p w U ψ u O y = 0 := by
  have hx : Function.Injective (Fin.cons y (locations O) : Cloud (O.1+1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => hy i hi,ho.2⟩
  unfold density
  rw [Function.comp_apply,source_read]
  change times _ (∑ j, u j * Φ (kernel a M
    (Fin.cons (Smooth.neutral p w j) (label U.spectrum U.seed ∘ colorAt O) : Fin (O.1+1) → Label s)
      (region (Fin.cons y (locations O))))) = 0
  simp only [odd_kernel p w U hd _ hq hx,map_zero,mul_zero,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
