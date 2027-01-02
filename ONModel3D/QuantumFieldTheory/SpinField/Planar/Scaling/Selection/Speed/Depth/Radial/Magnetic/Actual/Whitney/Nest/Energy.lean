module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Linear
import Mathlib.Tactic.Abel

/-! Keep the physical change on the whole panel and the added trial on a smaller panel. Both use the same deleted shells. -/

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

def total (h : s ≤ N) (H V : Layers A) (m : ℕ) : Word A (combine N m) → ℝ :=
  energy H (combine N m) + energy V (combine s m) ∘ extract (combine_mono m h)

def mask (P : Precision) (H V : Layers A) (r : ℕ) (h : s ≤ N)
    (R : Finset (Fin (d+1))) : Word (Word A m × U) N → ℝ :=
  panel P H r R + panel P V r R ∘ extract h

theorem mask_degree (P : Precision) (H V : Layers A) (r : ℕ) (h : s ≤ N) (d m : ℕ) (U : Type) :
    Degree 1 (fun R : Finset (Fin (d+1)) =>
      (mask P H V r h R : Word (Word A m × U) N → ℝ)) :=
  (degree P H r m N d U).add ((degree P V r m s d U).map (fun F => F ∘ extract h)
    fun _ _ => rfl)

theorem total_self (H V : Layers A) (m s : ℕ) :
    total (le_refl s) H V m = energy (H+V) (combine s m) := by
  exact (map_add (Update.Power.extensive A (combine s m)) H V).symm

theorem total_zero (h : s ≤ N) (V : Layers A) (m : ℕ) :
    total h 0 V m = energy V (combine s m) ∘ extract (combine_mono m h) := by
  unfold total
  rw [show energy (0 : Layers A) (combine N m) = 0 from
    map_zero (Update.Power.extensive A (combine N m)),zero_add]

theorem transport (P : Precision) (H V : Layers A) (r : ℕ) (h : s ≤ N)
    (R : Finset (Fin (d+1))) {a : ℕ} (ha : 0 < a) (har : a+r ≤ s) (hs : 16*a ≤ s) :
    (mask P H V r h R : Word (Word A m × U) N → ℝ) =
      (inner P H R r a + inner P V R r a) ∘ extract h +
        (outer P H R r a + outer P V R r a ∘ extract h) := by
  rw [mask,split P H R ha (hs.trans h),split P V R ha hs,inside_project P H R h har]
  funext x
  simp only [Pi.add_apply,Function.comp_apply]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
