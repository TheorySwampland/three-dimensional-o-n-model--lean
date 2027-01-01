module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Recover

/-! Give a reversible indexing of the complete set of marked packet and vacancy choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Draw (Marked Mark markedPackets mem_markedPackets Agrees output)
open Register (Geometry Packet)
open Stress.Fixed.Construction.Mesh.Root
open Lift (marker marked_only supplement)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A : Finset Site}
    {V D S : Finset (Finset Site)} {p q : Marked}

abbrev Free := Σ _ : Marked, Finset Site
abbrev Chosen := Σ _ : Marked, Finset (Finset Site)

def free (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) : Finset Free :=
  (markedPackets H S).sigma fun p => (M \ output m p.2).powerset

def chosen (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) : Finset Chosen :=
  (markedPackets H S).sigma fun p => p.1.powerset.filter (Vacancy m M p.2)

def addFree (m : ℕ) (b : Free) : Chosen := ⟨complete m b.1 b.2,b.1.1⟩
def pull (m : ℕ) (a : Chosen) : Free :=
  ⟨Draw.part a.1 a.2,Register.output m (a.1.1 \ a.2)⟩

variable {b : Free} {a : Chosen}

theorem mem_free :
    b ∈ free m H S M ↔ b.1 ∈ markedPackets H S ∧ b.2 ⊆ M \ output m b.1.2 := by
  rw [free,mem_sigma,mem_powerset]

theorem mem_chosen :
    a ∈ chosen m H S M ↔ a.1 ∈ markedPackets H S ∧ Vacancy m M a.1.2 a.2 := by
  rw [chosen,mem_sigma,mem_filter,mem_powerset]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.1,h.2⟩⟩

theorem addFree_mem (g : Geometry m H r u δ) (he : ∀ y ∈ M, marker m y ∈ S)
    (h : b ∈ free m H S M) : addFree m b ∈ chosen m H S M :=
  mem_chosen.mpr ⟨complete_inside g he (mem_free.mp h).1 (mem_free.mp h).2,
    complete_vacant (mem_free.mp h).2⟩

theorem pull_mem (h : a ∈ chosen m H S M) : pull m a ∈ free m H S M := by
  obtain ⟨hp,hv⟩ := mem_chosen.mp h
  obtain ⟨hs,hp⟩ := mem_markedPackets.mp hp
  have hh := (Draw.part_agrees hv.1).1
  exact mem_free.mpr ⟨mem_markedPackets.mpr ⟨hh.trans hs,hp.mono hh⟩,hv.free⟩

theorem pull_addFree (h : b ∈ free m H S M) : pull m (addFree m b) = b := by
  have hd : Disjoint b.2 (output m b.1.2) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp ((mem_free.mp h).2 hy)).2
  change (⟨Draw.part (complete m b.1 b.2) b.1.1,
    Register.output m ((complete m b.1 b.2).1 \ b.1.1)⟩ : Free) = b
  rw [complete_orig,recover_free hd]

theorem addFree_pull (h : a ∈ chosen m H S M) : addFree m (pull m a) = a := by
  have hv := (mem_chosen.mp h).2
  have he := Draw.part_fst hv.1
  have hs := complete_unique (Draw.part_agrees hv.1)
    (show Vacancy m M a.1.2 (Draw.part a.1 a.2).1 by rw [he]; exact hv)
  rw [he] at hs
  change (⟨complete m (Draw.part a.1 a.2) (Register.output m (a.1.1 \ a.2)),
    (Draw.part a.1 a.2).1⟩ : Chosen) = a
  rw [hs,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
