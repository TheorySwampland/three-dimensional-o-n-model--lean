module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Label
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Power

/-! The low part of any test is a combination of normalized labels. Its
coefficients are the readings after the full depth, so each energy pays for
the growth of its own label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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

variable {T : ℝ} {k p : ℕ}

/-- One column of a layer, viewed as a label with constant coefficients. -/
def columnLabel (V : Spectrum s T) (e : ℝ) (j : Band.EnergyIndex v T e) : Label s :=
  ⟨T,e,V.layer e,Pi.single j 1⟩

theorem entry_pull (V : Spectrum s T) {e : ℝ} {x : Test}
    (h : ∀ i : Band.EnergyIndex v T e, V.entry a M i (posterior s x) = 0)
    (i : Band.EnergyIndex v T e) : V.entry a M i x = 0 := by
  let N := (a.eval M).toRingHom.mapMatrix (V.layer e).correction
  let U := (a.eval M).toRingHom.mapMatrix (V.layer e).unipotent
  let w : Band.EnergyIndex v T e → B := fun j => V.entry a M j x
  have hNU : N * U = 1 := by
    rw [← map_mul,(V.layer e).correction_mul,map_one]
  have hU : U.mulVec w = 0 := by
    funext j
    have hj := h j
    rw [V.motion] at hj
    have hb : b^(-e) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_two.trans v.wide) _).ne'
    have hz := (smul_eq_zero.mp hj).resolve_left hb
    refine Eq.trans ?_ hz
    change ∑ i, a.eval M ((1 + (V.layer e).increment) j i) * w i = _
    simp only [Matrix.add_apply,map_add,add_mul,sum_add_distrib,Matrix.one_apply]
    congr 1
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp [w]
    · intro l _ hl
      simp [Ne.symm hl]
  have hw : w = 0 := by
    rw [← Matrix.one_mulVec w,← hNU,← Matrix.mulVec_mulVec,hU,Matrix.mulVec_zero]
  exact congrFun hw i

theorem entry_pull_power (V : Spectrum s T) {e : ℝ} (n : ℕ) {x : Test}
    (h : ∀ i : Band.EnergyIndex v T e, V.entry a M i (((posterior s)^n) x) = 0)
    (i : Band.EnergyIndex v T e) : V.entry a M i x = 0 := by
  induction n generalizing x i with
  | zero => simpa only [pow_zero,one_apply_eq_self] using h i
  | succ n ih =>
    refine entry_pull a M V (fun j => ih (fun l => ?_) j) i
    rw [← mul_apply_eq_comp,← pow_succ]
    exact h l

theorem low_column (V : Spectrum s T) (e : ℝ) (j : Band.EnergyIndex v T e) :
    V.low ((V.layer e).column j) = (V.layer e).column j := by
  rw [Band.Spectrum.low,LinearMap.sum_apply,
    sum_eq_single_of_mem e (Band.level_mem j)]
  · exact (V.dual e).column j
  · intro f _ hf
    exact (V.dual f).project_other (V.layer e) hf j

theorem low_input (V : Spectrum s T) (e : ℝ) (j : Band.EnergyIndex v T e) (n : ℕ) :
    V.low ((columnLabel V e j).input n) = (columnLabel V e j).input n := by
  change V.low ((V.layer e).normalized n (Pi.single j 1)) = (V.layer e).normalized n (Pi.single j 1)
  simp only [Band.Frame.normalized,Band.Frame.synth_apply,map_smul,map_sum,low_column]

/-- The combination of normalized labels with the readings after `n` steps. -/
def lowInput (V : Spectrum s T) (n : ℕ) (x : Test) : Test :=
  ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
    (Product.exists_section a M).choose (V.entry a M j (((posterior s)^n) x)) •
      (columnLabel V e j).input n

theorem entry_column (V : Spectrum s T) {e f : ℝ} (i : Band.EnergyIndex v T e)
    (j : Band.EnergyIndex v T f) (c : R) :
    V.entry a M i (c • (V.layer f).column j) = a.eval M c * V.entry a M i ((V.layer f).column j) := by
  rw [Band.Spectrum.entry,map_smul,smul_eq_mul,map_mul]
  rfl

private theorem power_lowInput (V : Spectrum s T) (n : ℕ) (x : Test) :
    ((posterior s)^n) (lowInput a M V n x) =
      ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
        (Product.exists_section a M).choose (V.entry a M j (((posterior s)^n) x)) •
          (V.layer e).column j := by
  simp only [lowInput,map_sum,map_smul,input_power _ le_rfl,Nat.sub_self]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  congr 1
  change (V.layer e).normalized 0 (Pi.single j 1) = _
  rw [Band.Frame.normalized_zero,Band.Frame.synth_apply,sum_eq_single_of_mem j (mem_univ j)]
  · rw [Pi.single_eq_same,one_smul]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    exact zero_smul R ((V.layer e).column i)

theorem low_agrees_input (V : Spectrum s T) (n : ℕ) (x : Test) :
    Product.Agrees a M (V.low x) (lowInput a M V n x) := by
  have hlow : V.low (lowInput a M V n x) = lowInput a M V n x := by
    simp only [lowInput,map_sum,map_smul,low_input]
  have hz (e : ℝ) (i : Band.EnergyIndex v T e) : V.entry a M i (x-lowInput a M V n x) = 0 := by
    refine entry_pull_power a M V n (fun j => ?_) i
    have h₁ := (low_agrees a M V (((posterior s)^n) x)).scalar ((V.dual e).row j)
    rw [V.low_read] at h₁
    rw [map_sub,power_lowInput]
    change a.eval M ((V.dual e).row j (_-_)) = 0
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr h₁
  intro J
  rw [← hlow,← sub_eq_zero,← map_sub,← map_sub,← map_sub]
  have h₂ := low_agrees a M V (x-lowInput a M V n x) J
  have h₃ : (∑ e ∈ Band.levels v T, ∑ i : Band.EnergyIndex v T e,
      (Product.exists_section a M).choose (V.entry a M i (x-lowInput a M V n x)) •
        (V.layer e).column i) = 0 := by
    refine sum_eq_zero fun e _ => sum_eq_zero fun i _ => ?_
    rw [hz,map_zero]
    exact zero_smul R ((V.layer e).column i)
  rw [h₂,h₃,map_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
