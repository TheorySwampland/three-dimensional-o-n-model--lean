module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin
import Mathlib.Tactic.Positivity

/-! In the original scale units the output at energy e advances
by its spectral matrix. All levels above the chosen circle have
bounded weighted coefficients in the stationary quotient. -/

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
open Letter.Period.Magnetic.Germ (WeakBound)

variable {e : ℝ} (V : Spectrum s T) (P : Fin q → Label s) (t : QuotientRing (Fin r) a.drift M)

def coefficient (x : Cloud q) (n : ℕ) (i : Band.EnergyIndex v T e) : B :=
  (t^q)^n * outputKernel a M V i P (region (smaller m n x))

theorem initial (x : Cloud q) (i : Band.EnergyIndex v T e) :
    coefficient a M V P t x 0 i = outputKernel a M V i P (region x) := by
  simp [coefficient,smaller]

private theorem restore (x : Cloud q) (n : ℕ) :
    b • region (smaller m (n+1) x) = region (smaller m n x) := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  funext i
  simp only [region,smaller,Pi.smul_apply,smul_eq_mul,pow_succ',mul_assoc,
    mul_inv_cancel_left₀ hb.ne']

variable {a M P t} (h : Available s) (ha : ∀ i, Advances a M t (P i))
    {x : Cloud q} (hx : Function.Injective x)

include h ha hx

theorem coefficient_step (n : ℕ) (i : Band.EnergyIndex v T e) :
    coefficient a M V P t x (n+1) i = b^(-e) • (coefficient a M V P t x n i +
      ∑ j, a.eval M ((V.layer e).increment i j) * coefficient a M V P t x n j) := by
  have hs := smaller_inj (m := m) (n+1) hx
  have hl : outputKernel a M V i (fun j => (P j).advance) (region (smaller m (n+1) x)) =
      t^q * outputKernel a M V i P (region (smaller m (n+1) x)) :=
    output_scaled h V i (fun j => ha j) hs
  rw [Smooth.output_dilation a M V h i _ (show region (smaller m (n+1) x) ∈ separated _ from hs),
    restore] at hl
  simp only [coefficient]
  rw [pow_succ,mul_assoc,← hl,mul_smul_comm,mul_add,mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weighted_step (γ : ℝ) (n : ℕ) (i : Band.EnergyIndex v T e) :
    γ^(n+1) • coefficient a M V P t x (n+1) i = (γ*b^(-e)) •
      (γ^n • coefficient a M V P t x n i +
        ∑ j, a.eval M ((V.layer e).increment i j) * (γ^n • coefficient a M V P t x n j)) := by
  rw [coefficient_step V h ha hx,pow_succ',smul_smul,mul_right_comm]
  simp only [← smul_smul,smul_add,Finset.smul_sum,mul_smul_comm]

theorem coefficient_bound {γ : ℝ} (hg : 0 ≤ γ) (he : γ < b^e)
    (i : Band.EnergyIndex v T e) :
    WeakBound (fun n => γ^n • coefficient a M V P t x n i) := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  have hc : γ*b^(-e) < 1 := by
    rw [Real.rpow_neg hb.le,← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos hb _)).mpr he
  refine perturbed (UniqueCFT.Rigidity.Arc.QuotientRing.residue_nil a.drift M a.experiment.zero)
    (x := fun n i => γ^n • coefficient a M V P t x n i)
    (D := fun i j => a.eval M ((V.layer e).increment i j))
    (fun j k => ?_) (by positivity) hc (weighted_step V h ha hx γ) i
  exact (Pair.residue_eval a M _).trans ((V.layer e).zero j k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
