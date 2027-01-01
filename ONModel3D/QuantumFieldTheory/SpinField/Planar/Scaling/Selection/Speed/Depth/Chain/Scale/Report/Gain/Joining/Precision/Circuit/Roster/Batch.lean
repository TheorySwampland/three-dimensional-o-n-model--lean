module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Activate

/-! Activate the genuine array of corrected laws for each complete child assignment, keeping arbitrary old letters in the tested payoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}
open Calibration.Parent (Central)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Raise (laws kernel marked)

variable {C : Type} [Fintype C] (pad : C)
    (P L : Site → Word C m → Law C) (a : Words C A) (d : Words C U)

open Regroup (activatedSum)
open Translation.Packet (packets)
open Translation.Vacuum (distant)
open Draw (attached outside Choice)

def lawsAt (y : ↥A) := P y.val (word pad d m y.val)

theorem array_mass :
    (Law.array (lawsAt (A := A) pad P d)).mass a = ∏ y ∈ A, pay pad P a d y := by
  rw [← prod_attach]
  refine prod_congr rfl fun y _ => ?_
  rw [pay,get_mem pad _ y.property]
  rfl

variable {G : Type} [AddCommMonoid G] [Module ℝ G]
    (f : Finset (Finset Site) → Words C U → Words C A → G)

local notation "S₀" => labels H U
local notation "D₀" => distant (lattice H) (labels H U) B
local notation "P₀" => labels H A

def readRow (p : Marked) (c : Choice m H S T) (M : Finset Site) :=
  ∑ x, ∑ z, activatedSum (pay pad P z x) (pay pad L z x)
    (fun V => f V x z) A M p c

theorem batch (g : Geometry m H r u δ)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (hB : B.image (Block.index 0 m) ⊆ M) (hM : M ⊆ A) :
    (∑ V ∈ packets H D₀, ∑ x, ∑ z,
      (Law.array (lawsAt (A := A) pad P x)).mass z • f V x z) =
    ∑ p ∈ attached m H S₀ M, if p.1 ∈ packets H D₀ then Draw.price p.1 •
      ∑ T ∈ packets H (outside m H P₀ M p), ∑ c : Choice m H S₀ T,
        Draw.cost c • readRow pad P L f p c M else 0 := by
  rw [sum_comm]
  have he (x : Words C U) :
      (∑ V ∈ packets H D₀, ∑ z,
        (Law.array (lawsAt (A := A) pad P x)).mass z • f V x z) =
        ∑ p ∈ attached m H S₀ M, if p.1 ∈ packets H D₀ then Draw.price p.1 •
          ∑ T ∈ packets H (outside m H P₀ M p), ∑ c : Choice m H S₀ T,
            Draw.cost c • ∑ z, activatedSum (pay pad P z x) (pay pad L z x)
              (fun V => f V x z) A M p c else 0 := by
    rw [sum_comm]
    have hz (z : Words C A) :=
      Regroup.activate (pay pad P z x) (pay pad L z x) (fun V => f V x z) g h hB hM
    simp_rw [array_mass,hz]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ packets H D₀
    · simp only [ite_eq_left hp,← smul_sum]
      refine congrArg (Draw.price p.1 • ·) ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp only [smul_sum]
    simp only [ite_eq_right hp,sum_const_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ packets H D₀
  · simp only [ite_eq_left hp,← smul_sum]
    refine congrArg (Draw.price p.1 • ·) ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp only [readRow,smul_sum]
  simp only [ite_eq_right hp,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
