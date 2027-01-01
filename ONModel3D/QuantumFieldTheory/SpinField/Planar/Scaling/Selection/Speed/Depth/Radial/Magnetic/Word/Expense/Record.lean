module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Every ready word admits the same sparse history, including the bottom marked sites and both reference sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words marks)
open Survey (extentBox thickness shell Index Sensed)
open Meet.Erase (inputs rows)
open Meet.Weight (start)
open Layout (budget diameter)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {m g j : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "S" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "H" => Entry.cost 1 j

def aperture (m g : ℕ) : Spacing :=
  ⟨(128 * (width m:ℝ) * ((g:ℝ)+1))⁻¹,inv_pos.mpr (by have := width_pos m; positivity)⟩

theorem aperture_le (m g : ℕ) : (aperture m g).val ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (width_pos m)))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

structure Record (K : Channel (width m) A) (g j : ℕ) (w : List Signal.Mark) : Prop where
  large : 25*width m ≤ j
  interior : Meet.Mixing.Interior K
  base : 1 < width m
  positive : 0 < g
  parcel : Contact.Parcel m g 0 j K w
  position : ∀ i : Index w, Layout.Placed m 1 j
    (diameter (aperture m g) (w.get i)) (w.get i).1
  upper : ∀ i : Index w, (w.get i).2.1 ≤ width m * width m^j

theorem record (b : Book κ) (hm : F.period = (width m:ℝ))
    (hc : Meet.Mixing.Interior K) (hb : b.unit.val ≤ 1) (he : 0 ≤ ε)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ w, Ready ε t j w → Record K g j (marks b t j w) := by
  obtain ⟨C,hC,hp⟩ := Contact.parcels F hm hc hb he hg hε 0
  obtain ⟨D,_,hd⟩ := Layout.schedule (N := 1) le_rfl hm (aperture_le m g) (aperture_le m g) hb
  obtain ⟨E,hE,hl⟩ := Contact.enlarge (F := F) (eventually_ge_atTop (25*width m))
    (hC.trans (le_max_left C D))
  refine ⟨E,(hC.trans (le_max_left C D)).trans hE,?_⟩
  intro t j hj w hw
  have hs := hd t j ((Layer.later (F.size_nonneg t) ((le_max_right C D).trans hE)).trans hj)
  refine ⟨hl t j hj,hc,Nat.one_lt_cast.mp (F.period_gt.trans_eq hm),hg,
    hp t j ((Layer.later (F.size_nonneg t) ((le_max_left C D).trans hE)).trans hj) w hw,
    hs.indexed hw,?_⟩
  intro i
  rw [Layout.located hw]
  exact hs.original _ (hw.safe.allowed _ (Target.atom_mem i))

namespace Record

variable (h : Record K g j w)
include h

theorem large' : 2 ≤ j := by
  have := h.large
  have := h.base
  omega

theorem sites : S ⊆ box (Probe.size B j) :=
  h.parcel.inside.trans (Layout.window_le m 1 (by have := h.large'; omega))

theorem allotment : j*H+j*H ≤ j^B := Entry.paired (N := 1) le_rfl h.large

theorem spare : H + H ≤ j^B :=
  (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by have := h.large'; omega : 0 < j))
    (Nat.le_mul_of_pos_left _ (by have := h.large'; omega : 0 < j))).trans h.allotment

theorem single (i : Index w) :
    Entry.Single K j H S (Set.univ : Set Site) (Y (w.get i)) := by
  refine ⟨Entry.thin_depth (h.position i) h.positive (h.parcel.gaps.2.2.2 i).1 (h.upper i),
    Entry.thin_card (h.position i),?_,fun _ _ => Set.mem_univ _⟩
  intro x hx
  exact Survey.included K Y w i (by
    simp only [Survey.support,mem_insert]; exact .inr (.inr (.inr hx)))

variable [Nonempty A]

theorem joint : Sensed K (j^B) j («S» := S) (I := Survey.Record Y w A)
    (fun x o => Survey.joint K Y w o x) := by
  have ha : Entry.Family K j H S Set.univ (fun i : Index w => Y (w.get i)) :=
    ⟨h.single,fun i l he => h.parcel.remote h.interior h.base h.positive i l he.symm⟩
  have hl : Fintype.card (Index w) ≤ j := by simpa [Index] using h.parcel.count
  have hd := (ha.bundle (Nat.mul_le_mul_right H hl)).sensed.widen
    ((Nat.le_add_right _ (j*H)).trans h.allotment)
  change Sensed K (j^B) j ha.read.prob
  exact hd

theorem draw (i : Index w) :
    Sensed K H j («S» := S) (I := Survey.Output Y w A i)
      (fun x o => Survey.singleDraw K Y w i o x) :=
  (h.single i).bundle.sensed

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
