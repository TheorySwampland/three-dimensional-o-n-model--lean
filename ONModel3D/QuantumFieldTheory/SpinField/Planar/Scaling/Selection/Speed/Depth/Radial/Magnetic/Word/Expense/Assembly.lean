module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Diameter

/-! Attach either the source letter or its terminal forecast to the same thin-ring experiment. The two displaced reference forecasts have a joint sparse history as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness shell Index Sensed axis)
open Layout (budget diameter smallBox outer)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "H" => Entry.cost 1 j
local notation "S" => box (extentBox m j)
namespace Record
variable (h : Record K g j w) (i : Index w)
local notation "a" => w.get i
local notation "d" => diameter (aperture m g) a
local notation "D" => (Prod.fst (Prod.snd (w.get i)) : ℕ)
local notation "r" => axis D
include h

theorem terminal : Entry.Single K j H S (outer m j d a.1 : Set Site)ᶜ (Y a) :=
  ⟨(h.single i).depth,(h.single i).card,(h.single i).within.trans h.parcel.inside,
    fun _ hx => h.outside i hx⟩

def thin : Kernel (StateSpace A m j) (Survey.Output Y w A i) :=
  Entry.sample K (Y a) (h.terminal i).within

theorem thin_uses : (h.thin i).Uses (outer m j d a.1 : Set Site)ᶜ :=
  (h.terminal i).uses

theorem zero_uses : ((h.zero i).read h.interior).Uses (outer m j d r : Set Site)ᶜ :=
  ((h.zero i).packet h.interior).uses.mono (fun _ hh => Set.disjoint_left.mp (h.separate i) hh)

theorem axis_uses :
    (pointKernel A ⟨r,(h.axial i).point⟩).Uses (outer m j d 0 : Set Site)ᶜ := by
  refine (point_uses A (⟨r,(h.axial i).point⟩ : ↥(box (extentBox m j)))).mono ?_
  refine Set.singleton_subset_iff.mpr ?_
  have hs : r ∈ outer m j d r := Position.narrow
    ((h.room i).within (by rw [sub_self,norm_zero]; positivity))
  exact fun he => Set.disjoint_left.mp (h.separate i) he hs

variable [Nonempty A]

theorem point_sensed :
    Sensed K (j^B) j ((h.thin i).join (pointKernel A ⟨a.1,(h.fits i).point⟩)).prob := by
  have h₁ : H + 1 ≤ j^B := (Nat.add_le_add_left
    (one_le_pow₀ (by have := h.large'; omega) : 1 ≤ H) H).trans h.spare
  exact Expense.point_sensed (h.terminal i).bundle.sensed _ h₁

theorem annulus_sensed :
    Sensed K (j^B) j ((h.thin i).join ((h.fits i).read h.interior)).prob :=
  ((h.terminal i).bundle.join ((h.fits i).packet h.interior).bundle
    disjoint_compl_left).sensed.widen h.spare

theorem pair_sensed :
    Sensed K (j^B) j (((h.zero i).read h.interior).join ((h.axial i).read h.interior)).prob :=
  (((h.zero i).packet h.interior).bundle.join ((h.axial i).packet h.interior).bundle
    (h.separate i)).sensed.widen h.spare

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
