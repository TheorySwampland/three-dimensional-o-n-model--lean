module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Archive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A branch of the archive includes each ancestral level below its
horizon. The same register bounds any collection of those cells
meeting a task, including the extra bottom reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (Grid Balls Density eligible shrink)
open March (Zone Prior Spacing)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R : ℝ} {k : ℕ} {i j : T}

open Ledger (Stamp Register)
open Frontier (Batch)
variable {U : Type} [DecidableEq U] [Fintype U]
    {S : Mesh T R k} {p a : ℝ} {A : Archive U}

structure Folder {U : Type} (S : Mesh T R k) (A : Archive U) (p a : ℝ) where
  level : T → ℕ
  height : ℕ → ℝ
  lower : 0 < p
  upper : p ≤ 1
  wide : 256 ≤ a
  branch : ∀ b i, ∃ f : Fin (level i - b) → U, Function.Injective f ∧
    ∀ j, p*S.radius i ≤ A.side (f j) ∧ A.side (f j) ≤ height b ∧
      dist (S.center i) (A.center (f j)) ≤ 60*S.radius i + A.side (f j)

namespace Folder

variable (F : Folder S A p a) (pivot last : ℕ) (D : ℝ)

def stamp (b : ℕ) := A.stamp F.lower F.upper F.wide (F.height b)

theorem branch_count (b : ℕ) (i : T) :
    F.level i ≤ b + ((F.stamp b).packet S.balls i).card := by
  obtain ⟨f,hf,h⟩ := F.branch b i
  let g : Fin (F.level i - b) → ↥((F.stamp b).packet S.balls i) :=
    fun j => ⟨f j,A.mem_stem.mpr (h j)⟩
  have hg : Function.Injective g := fun _ _ he => hf (congrArg Subtype.val he)
  have he := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,Fintype.card_coe] at he
  omega

def layout : Layout T :=
  Ledger.layout F.stamp S.balls F.level pivot last ((F.stamp 0).due D) S.apart
    F.branch_count S.no_self (fun _ _ h => S.symmetric h)

theorem register {m : ℕ} (ha : (256:ℝ)^(2*m+1) ≤ a) :
    Register F.stamp S.balls (F.layout pivot last D) m D where
  book _ _ := rfl
  wide _ := ha
  paid _ := le_rfl

theorem spacing (Z : Zone S.balls) : Spacing Z (F.layout pivot last D) :=
  S.spacing (fun _ _ => Iff.rfl) Z

variable {pivot last D} {b : ℕ} {I : Finset T}

theorem count (hb : Batch (F.layout pivot last D) b I) (U₀ : Finset U)
    (hu : ∀ u ∈ U₀, ∃ i ∈ I, p*S.radius i ≤ A.side u ∧ A.side u ≤ F.height b ∧
      dist (S.center i) (A.center u) ≤ 60*S.radius i + A.side u) :
    U₀.card ≤ 2*(F.stamp 0).due D*I.card := by
  have he : U₀ ⊆ (F.stamp b).book S.balls I := by
    intro u h
    obtain ⟨i,hi,he⟩ := hu u h
    exact mem_biUnion.mpr ⟨i,hi,A.mem_stem.mpr he⟩
  exact (card_le_card he).trans hb.count

end Folder

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
