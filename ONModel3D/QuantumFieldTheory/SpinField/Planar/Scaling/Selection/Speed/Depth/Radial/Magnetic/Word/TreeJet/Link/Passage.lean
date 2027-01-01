module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate

/-! Apply the universal exterior test to the actual bundle inside a selected shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A]
    {m j : ℕ} {K : Channel (width m) A}
    {N B g d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {r δ η ε : ℝ}
local notation "W" => box (Survey.extentBox m j)
variable {M : Model (↥(box (Survey.extentBox m j)) → A)}

set_option maxHeartbeats 1000000 in
theorem passage (hc : Meet.Mixing.Interior K) (h : Placed m N j d p)
    (hB : budget m N ≤ B) (hm : Transferable K B j k r δ η M)
    {P : Kernel (↥(box (Survey.extentBox m j)) → A) I}
    (v : Bundle K j (j*cost N j) ↑(Layout.inner m (j^N) d p) P) :
    TreeJet.Passage (A := A) (S := box (Survey.extentBox m j)) (I := I)
      (J := Output A (Layout.report m (j^N) d p)) M k r δ η ↑(Layout.outer m (j^N) d p)
      (sample K (Layout.report m (j^N) d p) (h.within hc)) P := by
  refine ⟨fun x y e => (presented hc h).bundle.reads e,fun x y e => v.reads ?_,
    fun o => sum_pos (fun x _ => mul_pos (M.positive x) (UniqueCFT.Report.Law.positive _ o))
      univ_nonempty,fun V hv => ?_⟩
  · intro z hz
    apply e
    rw [Finset.mem_coe] at hz ⊢
    unfold Layout.inner at hz
    unfold Layout.outer
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box] at hz ⊢
    exact hz.trans (Nat.cast_le.mpr (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _))
  obtain ⟨a⟩ : Nonempty A := inferInstance
  exact ⟨a,accurate hc h hB v (reveal_outside a hv) hm⟩

open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open Contact (Words marks)
variable {w : Words t} {k' : ℕ}
local notation "M₀" => marks book t j w

theorem thin_passage (hc : Meet.Mixing.Interior K) (h : Schedule m N R ρ book t j)
    (hw : Ready ε t j w) (hg : 32 ≤ g*ρ.val)
    (hp : Contact.Parcel m g k' j K M₀) (l : Index M₀)
    (hB : budget m N ≤ B) (hm : Transferable K B j k r δ η M) :
    let a := (M₀).get l
    Passage M k r δ η ↑(Layout.field m N ρ j a)
      (sample K (sensor m N ρ j a) ((h.indexed hw l).within hc))
      (sample K (thin m g j a) (original hc h hw hg hp l).within) :=
  passage hc (h.indexed hw l) hB hm ((original hc h hw hg hp l).bundle.mono
    (Set.Subset.refl _) (Nat.le_mul_of_pos_left _ (h.indexed hw l).positive))

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
