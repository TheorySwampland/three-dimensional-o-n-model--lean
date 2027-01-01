module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Balance

/-! The two independent defects of an insertion give precisely the projected defect in the response recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Center

open Network Network.Flow
open Slot (Mass)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ}
    (ρ : Group3 →* Equiv.Perm A) {P : Probes n F u}

local notation "W" => Mass F u
local notation "E" => (A → W)

theorem sum_mem (D : Values n E) (h : D ∈ letterKernel P) : sum D ∈ kernel P := by
  rw [sum_apply]
  exact (kernel P).sum_mem fun a _ => mem_letterKernel.mp h a

theorem background_mem (v : Values n W) (h : v ∈ kernel P) :
    (background v : Values n E) ∈ letterKernel P := by
  refine mem_letterKernel.mpr fun a => ?_
  change Local.letter (background v) a ∈ _
  rw [background_apply]
  exact (kernel P).smul_mem _ h

theorem defect {D : Values n E} {T : Values n W} (hd : D - average ρ D ∈ letterKernel P)
    (ht : sum D - T ∈ kernel P) :
    D - projection ρ D - background T ∈ letterKernel P := by
  have h := (letterKernel P).add_mem hd
    (background_mem (A := A) _ ((kernel P).sub_mem ht (sum_mem _ hd)))
  rw [projection_def]
  convert h using 1
  simp only [map_sub]
  abel

theorem small {L : ℕ → Values n E} {T : Values n W}
    (hd : Small (letterKernel P) (fun j => L j - average ρ (L j)))
    (ht : Small (kernel P) (fun j => sum (L j) - T)) :
    Small (letterKernel P) (fun j => L j - projection ρ (L j) - background T) := by
  have hs := hd.map (-(sum : Values n E →L[ℝ] Values n W)) (M := kernel P) (fun x hx => (kernel P).neg_mem (sum_mem x hx))
  have h := hd.add ((ht.add hs).map background (background_mem (A := A)))
  refine h.congr fun j => ?_
  rw [projection_def]
  simp only [map_add,map_sub,_root_.neg_apply,map_neg]
  convert (letterKernel P (A := A)).zero_mem using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Center
end
