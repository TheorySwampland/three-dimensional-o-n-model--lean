module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Change

/-! A layer evolves by a linear endomorphism over the stationary
algebra. If its initial output lies in the span of magnetic labels,
the whole sequence has their common scalar dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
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

variable {p q : ℕ} {T : ℝ}

variable (V : Spectrum s T) {e : ℝ}
local notation "I" => Band.EnergyIndex v T e

def propagation {E J : Type} [Fintype E] [CommRing J] [Algebra ℝ J]
    (ρ : ℝ) (D : E → E → J) : Module.End J (E → J) where
  toFun w i := ρ • (w i + ∑ j, D i j * w j)
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply,mul_add,sum_add_distrib,smul_add]
    abel
  map_smul' := by
    intro c x
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_add,mul_sum,
      mul_left_comm c,mul_smul_comm]

def transfer (e : ℝ) : Module.End B (Band.EnergyIndex v T e → B) :=
  propagation (b^(-e)) (fun i j => a.eval M ((V.layer e).increment i j))

theorem transfer_apply (w : I → B) (i : I) :
    transfer a M V e w i = b^(-e) • (w i + ∑ j, a.eval M ((V.layer e).increment i j) * w j) := by
  rfl

def column (e : ℝ) (W : Label s) (i : Band.EnergyIndex v T e) := V.entry a M i (W.input 0)

variable {a M} {t : QuotientRing (Fin r) a.drift M}

theorem Advances.eigen {W : Label s} (hw : Advances a M t W) (e : ℝ) :
    transfer a M V e (column a M V e W) = t • column a M V e W := by
  have hm : Selection.Return.Local.posterior s (W.input 0) = W.advance.input 0 := by
    rw [← W.advance_input 0]
    exact W.advance.frame.normalized_step 0 _
  funext i
  rw [transfer_apply,Pi.smul_apply,smul_eq_mul]
  unfold column
  rw [← V.motion,hm]
  exact hw 0 ((V.dual e).row i)

variable {P : Fin q → Label s} (h : Available s) (ha : ∀ i, Advances a M t (P i))
    {x : Cloud q} (hx : Function.Injective x)
include h ha hx

theorem iterate_step (n : ℕ) (e : ℝ) :
    coefficient a M V P t x (n+1) = transfer a M V e (coefficient a M V P t x n) := by
  funext i
  rw [transfer_apply,coefficient_step V h ha hx]

theorem absent (hz : ∀ j : I, outputKernel a M V j P (region x) = 0) (n : ℕ) :
    (coefficient a M V P t x n : I → B) = 0 := by
  induction n with
  | zero =>
    funext j
    rw [initial,hz]
    rfl
  | succ n ih => rw [iterate_step V h ha hx,ih,map_zero]

theorem common_power (W : Fin 2 → Label s) (hw : ∀ i, Advances a M t (W i))
    (c : Fin 2 → B)
    (hc : ∀ i : I, outputKernel a M V i P (region x) = ∑ j, c j * column a M V e (W j) i)
    (n : ℕ) :
    coefficient a M V P t x n = t^n • ∑ j, c j • column a M V e (W j) := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul]
    funext i
    rw [initial,hc,Finset.sum_apply]
    rfl
  | succ n ih =>
    rw [iterate_step V h ha hx,ih,map_smul,map_sum,pow_succ,← smul_smul]
    simp only [map_smul,fun i => (hw i).eigen V e,Finset.smul_sum]
    exact sum_congr rfl fun i _ => congrArg (fun z => t^n • z) (smul_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
