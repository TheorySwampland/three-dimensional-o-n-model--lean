module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Domain.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Place all the original rings and aperture sensors in a single enlarged box. The integer reference of each letter is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain

open Critical Network Filter Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (Placed Fits point diameter smallBox)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ}
    {m g j J j' : ℕ} {K : Channel (width m) A} {ρ : Spacing}
    {ε : ℝ} {t : F.Tone} {u : Words t} {v : List Signal.Mark} {y : Site}
local notation "β" => (width m : ℝ)

open Magnetic.Word.Cross (gap)
open Recovery.Layer.Band.Tree (extent width_extent)
open Expense (aperture)

theorem fit (hb : 1 < β) (ρ : Spacing) (hρ : ρ.val ≤ 1) :
    ∀ᶠ J : ℕ in atTop, ∀ a : Signal.Mark, a.2.1 ≤ width m * width m^J →
      Large m J a.2.1 → Fits m 1 J (diameter ρ a) := by
  obtain ⟨g,hg⟩ := exists_nat_ge (32/ρ.val)
  rw [div_le_iff₀ ρ.property,mul_comm] at hg
  filter_upwards [TreeJet.Layout.third_room 1 hb (Contact.sizeBox m) g] with J hJ a ha hl
  obtain ⟨r,hr,he⟩ := hl
  have hm := TreeJet.Layout.shrink (a := a) (m := m) (j := J) (N := 1) hg
    (by rw [he]; exact hJ r hr)
  obtain ⟨h₁,h₂⟩ := TreeJet.Layout.third_fit hb
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) (by decide : 0 < 32) hm
  refine ⟨⟨by exact_mod_cast hb,h₁⟩,?_,?_⟩
  · rw [TreeJet.Layout.cell,width_extent]
    exact h₂
  exact (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)).trans ha

theorem admissible (hb : 1 < β) (hg : 0 < g) :
    ∀ᶠ J : ℕ in atTop, ∀ v : List Signal.Mark, Survey.Spaced g v →
      (∀ i : Index v, Large m J (v.get i).2.1) →
      Survey.Admissible m g 0 (6*extentBox m J) (thickness 4 J) v := by
  filter_upwards [Survey.third_room hb (Contact.sizeBox m) g,
    Survey.quartic_gap 3 17] with J hJ hgap v hs hl
  have h₁ : 17 ≤ gap 0 (thickness 4 J) := (Nat.le_mul_of_pos_right _
    (pow_pos (zero_lt_one.trans_le (le_max_left 1 J)) 2)).trans hgap
  have hh : 0 < thickness 4 J := pow_pos (zero_lt_one.trans_le (le_max_left 1 J)) _
  refine ⟨h₁,hh,hs,fun i => ?_⟩
  obtain ⟨r,hr,he⟩ := hl i
  have ha := Survey.third_fit hb
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) hg (hJ r hr)
  rw [← he,Contact.sizeBox,mul_assoc] at ha
  refine ⟨ha.1,?_⟩
  rw [width_extent]
  exact ha.2.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < gap 0 (thickness 4 J)))

theorem available (hc : Meet.Mixing.Interior K) (hb : 1 < β) (hg : 0 < g) :
    ∀ᶠ J : ℕ in atTop, ∀ v : List Signal.Mark, v.length ≤ J → Survey.Spaced g v →
      (∀ i : Index v, ‖(v.get i).1‖ ≤ (smallBox m J:ℝ)) →
      (∀ i : Index v, (v.get i).2.1 ≤ width m * width m^J) →
      (∀ i : Index v, Large m J (v.get i).2.1) → Expense.Record K g J v := by
  filter_upwards [admissible hb hg,fit hb (aperture m g) (Expense.aperture_le m g),
    eventually_ge_atTop (25*width m)] with J ha hf hJ v hv hs hz hu hl
  have hd := ha v hs hl
  have hm : 1 < width m := by exact_mod_cast hb
  refine ⟨hJ,hc,hm,hg,⟨hv,hd,?_⟩,fun i => ⟨hf _ (hu i) (hl i),hz i,hJ,le_rfl⟩,hu⟩
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have h := Survey.support_width hc hm hg hd.2.1 (hd.2.2.2 i).1 hi
  have h₁ := hz i
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (hu i)
  apply mem_box_norm.mpr
  unfold smallBox at h₁
  unfold extentBox
  push_cast at h₁ h₂ ⊢
  linarith only [h,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain
end
