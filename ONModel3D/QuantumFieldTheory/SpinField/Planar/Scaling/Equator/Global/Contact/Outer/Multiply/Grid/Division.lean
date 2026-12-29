module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Supported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Cut.Split

/-! The same subdivision works in two passes. For a rectangular
exterior it uses only coordinate cuts. Once rectangles can be paired
with arbitrary bounded sets, a single tile can always be removed first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter UniqueCFT.Entropy Loop.Time.Light Loop.Time.Light.Recover
open Loop.Time.Light.Plane (samplePoint)
open Recovery.Plane.Local (rectangle)
open Recovery.Plane.Hole.Rectangle (LineSeparated)
open Rows (patch patch_fit)
open MeasureTheory
open Equator.Plane.Bridge (Config)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {A B D K : Set ℂ} {P Q : Patch}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {M : VonNeumannAlgebra H}

namespace Grid

open Recovery.Plane.Footprint.Exterior.Grid (Cell inset)

/-- The multiplication information available for a fixed outside set. -/
def Method (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (t : ℕ → ℝ) (K : Set ℂ) : Prop :=
  (Lines S t ∧ ∃ a b, K = rectangle a b) ∨ Boxes S t

def Division (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer)
    (t : ℕ → ℝ) (K A B : Set ℂ) : Prop :=
  Separates S t A (B ∪ K) ∨ (Separates S t A B ∧ Separates S t (A ∪ B) K)

theorem Division.product {Z : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (h : Division S t K A B) (hX : Supported V t A X) (hZ : Supported V t B Z)
    (hY : Supported V t K Y) (hx : Local S M Y X) (hz : Local S M Y Z) :
    Local S M Y (X*Z) := by
  rcases h with h|⟨h₁,h₂⟩
  · exact hz.prepend_separated hx.mem hX hZ hY h
  exact ⟨by rw [h₁ hX hZ]; exact M.mul_mem hx.mem hz.mem, h₂ (hX.mul hZ) hY⟩

variable {l w : ℝ} {s : Finset Cell}

theorem Method.single (h : Method S t K) (hK : IsCompact K) (hl : 0 < l) (hw : 0 < w)
    {p : Cell} (hd : Disjoint (tiles l w {p}) K) :
    Separates S t (tiles l w {p}) K := by
  rcases h with ⟨h,_,_,rfl⟩|h
  · refine h (tiles_compact ..) hK ?_
    rw [tiles_singleton] at hd ⊢
    exact inset_line hl hw hd
  rw [tiles_singleton] at hd ⊢
  exact h hK hd

theorem Method.divide (h : Method S t K) (hK : IsCompact K) (hl : 0 < l) (hw : 0 < w)
    (hs : 2 ≤ s.card) (hd : Disjoint (tiles l w s) K) :
    ∃ p q : Finset Cell,
      p.Nonempty ∧ q.Nonempty ∧ p ⊂ s ∧ q ⊂ s ∧ p ∪ q = s ∧ Disjoint p q ∧
        Division S t K (tiles l w p) (tiles l w q) := by
  rcases h with ⟨h,a,b,rfl⟩|h
  · have hn := Finset.card_pos.mp (show 0 < s.card by omega)
    rcases tiles_split_or_line hl hw hn hd with h₀|⟨p,q,hp,hq,hps,hqs,he,hdis,h₀⟩
    · obtain ⟨p,q,hp,hq,hps,hqs,he,hdis,h₁⟩ := tiles_split hl hw hs
      refine ⟨p,q,hp,hq,hps,hqs,he,hdis,Or.inr ⟨h (tiles_compact ..) (tiles_compact ..) h₁,?_⟩⟩
      rw [← tiles_union,he]
      exact h (tiles_compact ..) hK h₀
    exact ⟨p,q,hp,hq,hps,hqs,he,hdis,Or.inl
      (h (tiles_compact ..) ((tiles_compact ..).union hK) h₀)⟩
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hs
  have hp' : ({p} : Finset Cell) ⊂ s := by
    refine ⟨Finset.singleton_subset_iff.mpr hp,fun hh => ?_⟩
    exact hne (Finset.mem_singleton.mp (hh hq)).symm
  have hu : ({p} : Finset Cell) ∪ s.erase p = s := by
    rw [Finset.singleton_union,Finset.insert_erase hp]
  have hdis : Disjoint ({p} : Finset Cell) (s.erase p) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p s)
  refine ⟨{p},s.erase p,Finset.singleton_nonempty p,
    ⟨q,Finset.mem_erase.mpr ⟨hne.symm,hq⟩⟩,hp',Finset.erase_ssubset hp,hu,hdis,Or.inl ?_⟩
  have hd' : Disjoint (tiles l w {p}) (tiles l w (s.erase p) ∪ K) :=
    Set.disjoint_union_right.mpr ⟨tiles_disjoint hw hdis,hd.mono_left (tiles_mono _ _ hp'.1)⟩
  rw [tiles_singleton] at hd' ⊢
  exact h ((tiles_compact ..).union hK) hd'

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
