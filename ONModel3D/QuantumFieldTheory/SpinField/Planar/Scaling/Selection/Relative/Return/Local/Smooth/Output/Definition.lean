module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Variation.Slot
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Read the propagated product in an arbitrary output band. The
same movement of a single slot and the same defect identity work
before projection onto the stationary mean. -/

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
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Product (joint defect)
open Filter
open scoped Topology

variable {q : ℕ}

open Product (groupedSeries indices stepError)
open Meet.Restart.Layer (shiftMap_add)
open Digit.Hole (ShiftedTail)

variable {T d : ℝ} (V : Spectrum s T) (i : Band.EnergyIndex v T d)

local notation "Y" => (posterior s)
local notation "S" => shiftMap v.fixed v.homogeneous

def localProduct (s : Setup v r) (f : Fin q → Test) (z : Mesh q) :=
  groupedSeries s (indices q) f (sites z)

def output (P : Fin q → Label s) (n : ℕ) (z : Mesh q) :=
  V.entry a M i ((Y^n) (localProduct s (batch P n) z))

theorem output_step (P : Fin q → Label s) (n : ℕ) (z : Mesh q) :
    output a M V i P (n+1) (width m • z) - output a M V i P n z =
      V.entry a M i ((Y^n) (stepError s (indices q) (batch P (n+1)) (sites z))) := by
  simp only [output,localProduct,stepError,batch_step,map_sub,Band.Spectrum.entry,
    sites_scale,pow_succ,mul_apply_eq_comp]

private theorem change_slot (s : Setup v r) (f : Fin q → Test) (j : Fin q)
    (l : Fin 3) (z : Mesh q) :
    localProduct s f (z+Grid.axis (j,l)) - localProduct s f z =
      localProduct s (vary v (j,l) f) z := by
  let x := linear (S (Pi.single l 1)) (f j)
  have he : localProduct s f (z+Grid.axis (j,l)) =
      localProduct s (Function.update f j x) z := by
    apply grouped_congr
    intro k _
    rw [sites_axis]
    by_cases h : k = j
    · subst k
      simp only [ite_true,Function.update_self,x,Product.shift_add_apply]
    · simp only [h,ite_false,Function.update_of_ne h]
  have hj : j ∈ indices q := by simp [indices]
  have hu : Function.update f j (f j) = f := by
    funext k
    by_cases h : k = j
    · simp [h]
    · simp [Function.update_of_ne h]
  have h := grouped_update_sub (s := s) _ Product.indices_nodup f (sites z) j hj x (f j)
  rw [hu] at h
  rw [he]
  exact h
theorem output_difference (L : Dual ℝ B) (P : Fin q → Label s)
    (n : ℕ) (w : List (Axis q)) (z : Mesh q) :
    Grid.difference w (fun y => L (output a M V i P n y)) z =
      L (V.entry a M i ((Y^n) (localProduct s (differenced v w (batch P n)) z))) := by
  induction w generalizing z with
  | nil => rfl
  | cons u w ih =>
    obtain ⟨j,l⟩ := u
    change fwdDiff (1 • Grid.axis (j,l))
      (Grid.difference w (fun y => L (output a M V i P n y))) z = _
    rw [one_smul,fwdDiff,ih,ih]
    simp only [Band.Spectrum.entry,← map_sub,change_slot,differenced]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
