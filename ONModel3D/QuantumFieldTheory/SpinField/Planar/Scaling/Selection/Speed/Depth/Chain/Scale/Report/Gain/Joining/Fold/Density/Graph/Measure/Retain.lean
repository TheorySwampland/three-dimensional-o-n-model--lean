module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Reserved
import Mathlib.Tactic.Positivity

/-! Only the explicitly new labels and a bounded number of points near a clear sphere have to be treated separately. Every other leg of the word is read on the original chart. -/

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

open Reconcile.Dynamic (dual state)

def Capacity (ε : ℝ) (K : ℕ) : Prop :=
  ∀ {I : Type} (s : Finset I) (f : I → Point 2) (z : Point 2) (r : ℝ),
    0 < r → (∀ i ∈ s, radius (f i-z) ≤ r) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε*r < radius (f i-f j)) → s.card ≤ K

theorem capacity (hε : 0 < ε) : ∃ K, Capacity ε K := packing hε

variable {K : ℕ} {g : Sphere}

theorem recorded (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (ha : Allowed a) (b : Book κ) :
    Appears b.unit F.ratio.val v (atUnit b (unit F v) t a) ((unit F v).val*scale t a) := by
  have h := (appears b ha).resize (unit F v)
  rw [ht,restore] at h
  exact h

theorem Capacity.near (h : Capacity ε K) (hε : 0 ≤ ε)
    (hu : Ready ε t j' u) (hs : s ⊆ u.toFinset)
    (hsmall : ∀ i ∈ s, radius ((atUnit b (unit F v) t i).1-g.1) ≤ g.2.val)
    (hlarge : ∀ i ∈ s, g.2.val ≤ (unit F v).val * scale t i) :
    s.card ≤ K := by
  refine h s (fun i => (atUnit b (unit F v) t i).1) g.1 g.2.val g.2.property hsmall ?_
  intro i hi l hl hne
  have hi' := Multiset.mem_toFinset.mp (hs hi)
  have hl' := Multiset.mem_toFinset.mp (hs hl)
  have hh := hlarge i hi
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right
    (mul_nonneg (unit F v).property.le
      (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) l).le))) hε)
    (scaled_apart (b := b) hu (unit F v) hi' hl' hne)

private theorem by_predicate {I J : Type} (s : Finset I) (p : I → Prop)
    [h : DecidablePred p] (f : I → J) :
    s.val.map f = (s.filter p).val.map f + (s.filter fun x => ¬ p x).val.map f := by
  have he : h = (fun x => Classical.propDecidable (p x)) := Subsingleton.elim _ _
  subst h
  exact partition s p f

private theorem count_predicate {I : Type} (s : Finset I) (p : I → Prop)
    [h : DecidablePred p] :
    s.card = (s.filter p).card + (s.filter fun x => ¬ p x).card := by
  have he : h = (fun x => Classical.propDecidable (p x)) := Subsingleton.elim _ _
  subst h
  exact split_count s p

set_option maxHeartbeats 1500000 in
theorem Reserved.retain (h : Reserved F b t₀.val.val v g P) (hε : 0 ≤ ε)
    (hK : Capacity ε K)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (h₀ : ∀ a : Cut.Atom (Contact.form t₀), Allowed a →
      F.period^(-(j:ℝ)/3) ≤ scale t₀ a)
    (hR : R ≤ g.2.val) (hu : Ready ε t j' u) (hj : u.card ≤ j) :
    Mixed (Old b t₀ ε j g.1 R) (P+K) (u.map (atUnit b (unit F v) t)) := by
  obtain ⟨S,hS,hm⟩ := h
  let f := atUnit b (unit F v) t
  let good := fun i => f i ∉ S ∧ R < radius ((f i).1-g.1)
  let D := u.toFinset.filter fun i => ¬ good i
  have hd : D.card ≤ P+K := by
    rw [count_predicate D (fun i => f i ∈ S)]
    refine Nat.add_le_add ((card_le_card_of_injOn f
      (fun _ hi => (mem_filter.mp hi).2) ?_).trans hS) ?_
    · exact (distinct hε hu b (unit F v)).mono (fun _ hi =>
        (mem_filter.mp (mem_filter.mp hi).1).1)
    have hsmall (i) (hi : i ∈ D.filter (fun x => ¬ f x ∈ S)) :
        radius ((f i).1-g.1) ≤ g.2.val := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact (le_of_not_gt (fun hh => (mem_filter.mp h₁).2 ⟨h₂,hh⟩)).trans hR
    refine hK.near (b := b) (v := v) (g := g) hε hu (fun _ hi =>
      (mem_filter.mp (mem_filter.mp hi).1).1) hsmall fun i hi => ?_
    have hi' := hu.safe.allowed i
      (Multiset.mem_toFinset.mp (mem_filter.mp (mem_filter.mp hi).1).1)
    exact ((hm _ _ (recorded ht hi' b)).resolve_left (mem_filter.mp hi).2).2 (hsmall i hi)
  have ho : Old b t₀ ε j g.1 R ((u.toFinset.filter good).val.map f) := by
    refine lift hε hu hj (filter_subset _ _) h₀ (fun i hi => ?_)
      (fun _ hi => (mem_filter.mp hi).2.2)
    have hi' := hu.safe.allowed i (Multiset.mem_toFinset.mp (mem_filter.mp hi).1)
    exact ((hm _ _ (recorded ht hi' b)).resolve_left (mem_filter.mp hi).2.1).1
  refine ⟨_,_,Or.inl ho,show (D.val.map f).card ≤ P+K from (Multiset.card_map ..).trans_le hd,?_⟩
  have he : u.toFinset.val = u := Multiset.dedup_eq_self.mpr hu.safe.nodup
  exact (congrArg (Multiset.map f) he.symm).trans (by_predicate u.toFinset good f)

theorem Tracked.retain (h : Tracked F b t₀.val.val v P) (hε : 0 ≤ ε)
    (hf : 4 ≤ F.protect) (hc : Room.ClearAt F v g) (hK : Capacity ε K)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (h₀ : ∀ a : Cut.Atom (Contact.form t₀), Allowed a →
      F.period^(-(j:ℝ)/3) ≤ scale t₀ a)
    (hR : R ≤ g.2.val) (hu : Ready ε t j' u) (hj : u.card ≤ j) :
    Mixed (Old b t₀ ε j g.1 R) (P+K) (u.map (atUnit b (unit F v) t)) :=
  (h.clear hf hc).retain hε hK ht h₀ hR hu hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
