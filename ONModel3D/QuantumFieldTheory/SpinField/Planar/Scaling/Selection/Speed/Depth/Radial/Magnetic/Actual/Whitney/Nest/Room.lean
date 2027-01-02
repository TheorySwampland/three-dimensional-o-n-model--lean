module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Control
import Mathlib.Tactic.Ring

/-! The larger panel can have any fixed multiple of the fine radius. Enlarge the auxiliary block used in the volume estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

variable {L : ℕ} {c C ρ : ℝ}

def wide (L m : ℕ) := L*(width m + m)*width m + m

theorem span_wide (L m s : ℕ) :
    combine (2*s) m ≤ combine (2*s) (wide L m) := by
  have hm : m ≤ wide L m := Nat.le_add_left ..
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold width; omega)) hm

theorem room (hs : 1 ≤ s) (hN : N ≤ L*combine s m) :
    combine N m ≤ combine (2*s) (wide L m) := by
  have ht : combine s m ≤ s*(width m + m) := by
    rw [combine,mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hs) _
  have hu := (Nat.mul_le_mul_right (width m) (hN.trans (Nat.mul_le_mul_left L ht)))
  rw [show L * (s * (width m + m)) * width m = s * (L*(width m + m)*width m) by ring] at hu
  refine Nat.add_le_add (hu.trans (Nat.mul_le_mul (by omega) ?_)) (Nat.le_add_left ..)
  exact (Nat.le_add_right _ m).trans (show wide L m ≤ width (wide L m) by
    change wide L m ≤ 2 * wide L m + 1
    omega)

theorem ready_wide (L m d k : ℕ) (hδ : 0 < δ) (hc : 0 < c) (D C : ℝ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∃ P, Ready P m d k s δ D c C ρ ∧
      ∀ N, N ≤ L*combine s m → Within P (combine N m) := by
  obtain ⟨ρ,hρ,h⟩ := ready (wide L m) d k hδ hc D C
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with s ht hs
  obtain ⟨P,hP⟩ := ht
  exact ⟨P,⟨hP.exact,hP.guard,hP.panel.lower (span_wide ..),hP.budget,hP.large,hP.tail,
    hP.shield,hP.error⟩,fun _ hN => hP.panel.lower (room hs hN)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
