module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Step

/-! A fixed finite catalogue contains all preimages of one given parent support, independent of the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Draw (Marked Mark output)
open Register (Geometry Packet)
open Stress.Fixed.Construction.Mesh.Root
open Lift (marker marked_only supplement)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A : Finset Site}
    {V D S : Finset (Finset Site)} {p q : Marked}
open Draw (choices mem_choices Covers)
open Precision.Count (Connected neighbors)
variable {S' : Finset (Finset Site)} {Y : Finset Site}

def region (m : ℕ) (H : ℝ) (Y : Finset Site) :=
  Y.biUnion (fun y => neighbors ((m:ℝ)+54*H) (Block.center 0 m y))

def catalogue (m : ℕ) (H : ℝ) (Y : Finset Site) :=
  (region m H Y).powerset.filter (Connected H)

theorem covers (m : ℕ) (hH : 0 ≤ H) (Y : Finset Site) : Covers m H Y (catalogue m H Y) := by
  rintro p hc rfl X hX
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hc.1.connected _ hX⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := Draw.covered p.2 hX (hc.1.connected _ hX) hH m hx
  refine mem_biUnion.mpr ⟨y,Draw.subset_output m p.2 hX hy,?_⟩
  rw [dist_eq_norm] at hd
  exact mem_image.mpr ⟨x-Block.center 0 m y,Critical.mem_box_norm.mpr (hd.trans (Nat.le_ceil _)),
    sub_add_cancel _ _⟩

theorem choices_eq (hc : Covers m H Y S) (hc' : Covers m H Y S') :
    choices m H S Y = choices m H S' Y := by
  ext e
  rw [mem_choices,mem_choices]
  exact ⟨fun h => ⟨hc' _ h.2.1 h.2.2,h.2⟩,fun h => ⟨hc _ h.2.1 h.2.2,h.2⟩⟩

theorem always (m : ℕ) (hH : 0 ≤ H) (Y : Finset Site) :
    ∀ᶠ S in Filter.atTop, Covers m H Y S :=
  (Filter.eventually_ge_atTop (catalogue m H Y)).mono
    fun _ hs p hp he => (covers m hH Y p hp he).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
