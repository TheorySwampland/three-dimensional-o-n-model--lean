module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Inclusion

/-! Remove any one old observation, in particular the unique close
magnetic point. All other slots keep their earlier interpretation,
and the removed occurrence is added to the finite exceptional list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book)
open QFTInfra.Foundation (Point)
open Limb (tied lettersAt origin)
open Contact (marks Words)
open Survey (Index)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {j n P : ℕ} {i : ℤ}
    {t t₀ : F.Tone} {u : Words t} {u₀ : Words t₀} {ε : ℝ}
    {z : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg}

omit [Fintype κ] in
theorem subword {v : Words t₀} (hw : Ready ε t₀ j u₀) (h : v ≤ u₀) :
    Ready ε t₀ j v := by
  have hs : v ⊆ u₀ := Multiset.subset_of_le h
  exact ⟨⟨fun _ ha => hw.safe.allowed _ (hs ha),Multiset.nodup_of_le h hw.safe.nodup,
    fun _ ha _ hb => hw.safe.apart _ (hs ha) _ (hs hb)⟩,(Multiset.card_le_card h).trans hw.length,
    fun _ ha => hw.units _ (hs ha),fun _ ha _ hb => hw.positions _ (hs ha) _ (hs hb)⟩

local notation "V" => mixed b t z (origin t₀) r n j i u
local notation "M" => tied F b z (origin t₀) (Signal.step F j) r n

theorem drop (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : relabel b t i u = u₀.map (lettersAt b t₀) + w) (hp : w.card ≤ P)
    {a : Cut.Atom (Contact.form t₀)} (ha : a ∈ u₀) :
    let A := marks b t₀ j (u₀.erase a)
    ∃ e : Index A ↪ Index V, (∀ k, (V).get (e k) = A.get k) ∧
      (V).length ≤ A.length + (P+1) ∧
      ∀ k, (∀ j, e j ≠ k) → ∃ q ∈ lettersAt b t₀ a ::ₘ w, M q = (V).get k := by
  have hm : Remote F b t₀ z r n j (u₀.erase a) :=
    fun _ h => hr _ (Multiset.mem_of_le (Multiset.erase_le _ _) h)
  have he : relabel b t i u = (u₀.erase a).map (lettersAt b t₀) + (lettersAt b t₀ a ::ₘ w) := by
    rw [hs,Multiset.add_cons,← Multiset.cons_add,← Multiset.map_cons,Multiset.cons_erase ha]
  exact inclusion (subword hw (Multiset.erase_le _ _)) hm he
    (by rw [Multiset.card_cons]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
