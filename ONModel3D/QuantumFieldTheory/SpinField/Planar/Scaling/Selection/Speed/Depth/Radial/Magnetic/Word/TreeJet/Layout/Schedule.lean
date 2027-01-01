module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Alignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common linear starting threshold for every allowed reading, including
the terms of the inverse matrices and every level of a chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

structure Placed (m N j d : ℕ) (p : Site) : Prop where
  fits : Fits m N j d
  center_le : ‖p‖ ≤ (smallBox m j:ℝ)
  large : 25*width m ≤ j
  exponent : 1 ≤ N

structure Schedule (m N : ℕ) (R ρ : Spacing) (b : Book κ) (t : F.Tone) (j : ℕ) : Prop where
  mark : ∀ i : Chain (Contact.form t), ∀ k < (Contact.form t).2.2 i + 1,
    Placed m N j (span R t j i k) (pin t j i)
  leg : ∀ u : Cut.Atom (Contact.form t), Allowed u →
    Placed m N j (diameter ρ (point b t j u)) (point b t j u).1
  original : ∀ u : Cut.Atom (Contact.form t), Allowed u →
    (point b t j u).2.1 ≤ width m * width m^j

theorem schedule (hN : 1 ≤ N) (hm : F.period = (width m : ℝ))
    (hR : R.val ≤ 1) (hρ : ρ.val ≤ 1) (hb : b.unit.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      Schedule m N R ρ b t j := by
  obtain ⟨C,hC,hc⟩ := spans N hm hR
  obtain ⟨D,_,hd⟩ := aperture N hm hρ hb
  obtain ⟨E,hE,he⟩ := Contact.enlarge (F := F)
    (eventually_ge_atTop (25*width m)) (hC.trans (le_max_left C D))
  refine ⟨E,(hC.trans (le_max_left C D)).trans hE,fun t j hj => ?_⟩
  have hi := hc t j ((Layer.later (F.size_nonneg t) ((le_max_left C D).trans hE)).trans hj)
  have hv := hd t j ((Layer.later (F.size_nonneg t) ((le_max_right C D).trans hE)).trans hj)
  exact ⟨fun i k hk => ⟨hi i k hk,pin_le hm t j i,he t j hj,hN⟩,
    fun u hu => ⟨(hv u hu).1,point_le hm hu j b,he t j hj,hN⟩,
    fun u hu => (hv u hu).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
