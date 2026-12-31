module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Grid
public import UniqueCFT.Analysis.Rigidity.Ward.Generator

/-! The two components of the mixed column and the projected insertion at a new point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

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


open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

local instance (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open UniqueCFT.Rigidity.Profile (Vector Cutoff exterior separation)
open UniqueCFT.Rigidity (Ward.approximation Ward.regulated Ward.logRadius Ward.GridValue Ward.FinitePart
  Ward.Removable Ward.Small Ward.average Ward.insert)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel Grid.point)


variable {n q : ℕ}

def left (r n : ℕ) : ((Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inl j)

def right (r n : ℕ) : ((Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j)

def pad (r n : ℕ) : (Fin r → Jet ℂ n) →L[ℝ] (Fin r ⊕ Fin 2) → Jet ℂ n :=
  ContinuousLinearMap.pi (Sum.elim (fun j => ContinuousLinearMap.proj j) (fun _ => 0))

def spin (r n : ℕ) : (Fin 2 → Jet ℂ n) →L[ℝ] (Fin r ⊕ Fin 2) → Jet ℂ n :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0) (fun j => ContinuousLinearMap.proj j))

theorem left_pad (x : Fin r → Jet ℂ n) : left r n (pad r n x) = x := rfl
theorem right_spin (x : Fin 2 → Jet ℂ n) : right r n (spin r n x) = x := rfl
theorem left_spin (x : Fin 2 → Jet ℂ n) : left r n (spin r n x) = 0 := rfl
theorem right_pad (x : Fin r → Jet ℂ n) : right r n (pad r n x) = 0 := rfl

theorem split (x : (Fin r ⊕ Fin 2) → Jet ℂ n) : pad r n (left r n x) + spin r n (right r n x) = x := by
  funext j
  cases j with
  | inl i => exact add_zero _
  | inr i => exact zero_add _

theorem parts {x y : (Fin r ⊕ Fin 2) → Jet ℂ n} (h₀ : left r n x = left r n y) (h₁ : right r n x = right r n y) :
    x = y := by
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr i => exact congrFun h₁ i

/-- The direct sum of the actions on the two spaces. -/
def both {l : ℕ} (U : (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ l)
    (V : (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ l) :
    ((Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ] (Fin r ⊕ Fin 2) → Jet ℂ l :=
  (pad r l).comp (U.comp (left r n)) + (spin r l).comp (V.comp (right r n))

variable {l : ℕ} (U : (Fin r → Jet ℂ n) →L[ℝ] Fin r → Jet ℂ l)
    (V : (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ l)

theorem left_both (x : (Fin r ⊕ Fin 2) → Jet ℂ n) : left r l (both U V x) = U (left r n x) := by
  rw [both,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply (spin r l),map_add,left_pad,left_spin,add_zero]
  rfl

theorem right_both (x : (Fin r ⊕ Fin 2) → Jet ℂ n) : right r l (both U V x) = V (right r n x) := by
  rw [both,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply (spin r l),map_add,right_pad,right_spin,zero_add]
  rfl

theorem both_pad (x : Fin r → Jet ℂ n) : both U V (pad r n x) = pad r l (U x) := by
  apply parts
  · rw [left_both,left_pad,left_pad]
  rw [right_both,right_pad,right_pad,map_zero]

theorem both_spin (x : Fin 2 → Jet ℂ n) : both U V (spin r n x) = spin r l (V x) := by
  apply parts
  · rw [left_both,left_spin,left_spin,map_zero]
  rw [right_both,right_spin,right_spin]

def projection (r n : ℕ) := (pad r n).comp (left r n)

theorem projection_both (x : (Fin r ⊕ Fin 2) → Jet ℂ n) :
    projection r l (both U V x) = both U V (projection r n x) := by
  rw [projection,projection,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    left_both,both_pad]

def incoming (W : (Fin r ⊕ Fin 2) → Label s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (q : ℕ) :=
  restricted (projection r n) (extra a M W φ q)

theorem incoming_extend (W : (Fin r ⊕ Fin 2) → Label s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (x : Region q) (y : Vector) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (u : Fin r → Jet ℂ n) :
    incoming a M W φ q (UniqueCFT.Rigidity.Profile.extend x y) (UniqueCFT.Rigidity.Ward.extendSlots c (pad r n u)) =
      mixed a M W φ (q+1) (front y x) (Fin.cons (pad r n u) c) := by
  rw [incoming,restricted,trim_fixed _ _ rfl,inserted]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
