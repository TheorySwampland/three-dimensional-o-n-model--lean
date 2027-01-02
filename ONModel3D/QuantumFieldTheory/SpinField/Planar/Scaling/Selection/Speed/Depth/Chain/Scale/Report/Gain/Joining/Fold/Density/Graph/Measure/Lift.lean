module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Separation
import Mathlib.Tactic.Positivity

/-! Lift a separated subword of a normalized fragment to a ready word in the old diagram. Scaling the comparison units along with the physical locations preserves the separation inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

open Finset
variable {t₀ : F.Tone} {j' : ℕ} {c : Spacing} {s : Finset (Cut.Atom (Contact.form t))}

def atUnit (b : Book κ) (c : Spacing) (t : F.Tone) := resizeLeg c ∘ lettersAt b t

theorem distinct (hε : 0 ≤ ε) (hu : Ready ε t j' u) (b : Book κ) (c : Spacing) :
    Set.InjOn (atUnit b c t) (↑u.toFinset : Set (Cut.Atom (Contact.form t))) := by
  intro i hi h hh he
  by_contra hn
  have hd := scaled_apart (b := b) hu c (Multiset.mem_toFinset.mp hi)
    (Multiset.mem_toFinset.mp hh) hn
  change ε*_ < radius ((atUnit b c t i).1 - (atUnit b c t h).1) at hd
  rw [he,Room.radial_zero] at hd
  have hp (r : Cut.Atom (Contact.form t)) : 0 < scale t r :=
    Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) _
  exact hd.not_ge (mul_nonneg hε (add_nonneg (mul_nonneg c.property.le (hp _).le)
    (mul_nonneg c.property.le (hp _).le)))

theorem lift (hε : 0 ≤ ε) (hu : Ready ε t j' u) (hj : u.card ≤ j)
    (hs : s ⊆ u.toFinset)
    (h₀ : ∀ a : Cut.Atom (Contact.form t₀), Allowed a →
      F.period^(-(j:ℝ)/3) ≤ scale t₀ a)
    (he : ∀ i ∈ s, Appears b.unit F.ratio.val t₀.val.val
      (atUnit b c t i) (c.val*scale t i))
    (hf : ∀ i ∈ s, R < radius ((atUnit b c t i).1-z)) :
    Old b t₀ ε j z R (s.val.map (atUnit b c t)) := by
  choose f ha hl hd using fun i : ↥s => (he i i.property).atom
  have hi (i : ↥s) : i.val ∈ u := Multiset.mem_toFinset.mp (hs i.property)
  have hinj : Function.Injective f := by
    intro i h hh
    refine Subtype.ext (distinct hε hu b c (hs i.property) (hs h.property) ?_)
    rw [← hl,← hl,hh]
  let w := (univ : Finset (↥s)).val.map f
  have hw (r) (hr : r ∈ w) : ∃ i : ↥s, f i = r := by
    obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hr
    exact ⟨i,he⟩
  have hallow (r) (hr : r ∈ w) : Allowed r := by
    obtain ⟨i,rfl⟩ := hw r hr
    exact ha i
  refine ⟨w,⟨⟨hallow,Multiset.Nodup.map hinj (nodup _),?_⟩,?_,?_,?_⟩,?_,?_⟩
  · intro r hr v hv hne
    obtain ⟨i,rfl⟩ := hw r hr
    obtain ⟨h,rfl⟩ := hw v hv
    have ha := scaled_apart (b := b) hu c (hi i) (hi h) (fun he => hne (congrArg f (Subtype.ext he)))
    change ε*_ < radius ((atUnit b c t i).1 - (atUnit b c t h).1) at ha
    rw [← hl i,← hl h,← hd i,← hd h] at ha
    unfold lettersAt Book.labels at ha
    rw [Cut.label_loc,Cut.label_loc] at ha
    exact ha
  · unfold w
    rw [Multiset.card_map,← Finset.card_def,card_univ,Fintype.card_coe]
    exact (card_le_card hs).trans ((Multiset.toFinset_card_of_nodup hu.safe.nodup).trans_le hj)
  · exact fun r hr => ⟨h₀ r (hallow r hr),(Magnetic.Word.Geometry.limits t₀ r (hallow r hr)).2⟩
  · exact fun i hi h hh => Magnetic.Word.Geometry.diameter t₀ _ _ (hallow i hi) (hallow h hh)
  · intro r hr
    obtain ⟨i,rfl⟩ := hw r hr
    rw [hl i]
    exact hf _ i.property
  unfold w
  rw [Multiset.map_map,← enumerate s,Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => hl i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
