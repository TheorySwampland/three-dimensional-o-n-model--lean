module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipMask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Project

/-! A finite undirected set of half-edges determines a fixed mask. Its
closure under pairing is decided at the finitely many sites it meets.
Both this test and the reversal commute with any enclosing box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Loop

variable {D : Finset Address} {Λ : Finset Site}

def bases (D : Finset Address) : Finset Site := D.image Prod.fst

def CrossClosed (D : Finset Address) : Prop := ∀ p, cross p ∈ D ↔ p ∈ D

def mask (D : Finset Address) (p : Address) : Bool := decide (p ∈ D)

theorem mask_cross (hc : CrossClosed D) (p : Address) : mask D (cross p) = mask D p := by
  simp only [mask,hc p]

theorem mask_off {x : Site} (hx : x ∉ bases D) (i : Index) : mask D (x,i) = false := by
  have h : (x,i) ∉ D := fun hi => hx (Finset.mem_image.mpr ⟨(x,i),hi,rfl⟩)
  simp [mask,h]

def paired (D : Finset Address) : Set Network :=
  {ω | ∀ x ∈ bases D, ∀ j : HalfEdge (ω.2 x).1,
    mask D (x,indexOf ((ω.2 x).2.val j)) = mask D (x,indexOf j)}

theorem paired_congr (D : Finset Address) {ω η : Network}
    (h : ∀ x ∈ bases D, ω.2 x = η.2 x) : ω ∈ paired D ↔ η ∈ paired D := by
  let P := fun (x : Site) (w : SitePair) =>
    ∀ j : HalfEdge w.1, mask D (x,indexOf (w.2.val j)) = mask D (x,indexOf j)
  change (∀ x ∈ bases D, P x (ω.2 x)) ↔ ∀ x ∈ bases D, P x (η.2 x)
  exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]

def reverse (D : Finset Address) (ω : Network) : Network := applyMask ω (mask D)

theorem reverse_involutive (D : Finset Address) : Function.Involutive (reverse D) :=
  fun ω => applyMask_twice ω _

theorem measurable_reverse (D : Finset Address) : Measurable (reverse D) :=
  measurable_applyMask.comp (measurable_id.prodMk measurable_const)

def boxMask (Λ : Finset Site) (D : Finset Address) : BoxMask Λ :=
  fun e k => mask D (referenceAt e.val k)

theorem internal_boxMask (hc : CrossClosed D) (h : bases D ⊆ Λ) :
    InternalMask (boxMask Λ D) := by
  intro e he k
  have hn : referenceAt e.val k ∉ D := by
    intro hp
    have hx := (hc _).mpr hp
    apply he
    exact ⟨h (Finset.mem_image.mpr ⟨_,hp,rfl⟩),h (Finset.mem_image.mpr ⟨_,hx,rfl⟩)⟩
  simp [boxMask,mask,hn]

theorem siteMask_boxMask (hc : CrossClosed D) (x : ↥Λ) {n : Side → ℕ} (j : HalfEdge n) :
    siteMask (boxMask Λ D) x j = mask D (x.val,indexOf j) := by
  let p : Address := (x.val,indexOf j)
  change mask D (referenceAt (sideBond p.1 p.2.1) p.2.2) = mask D p
  rw [referenceAt_sideBond]
  split
  · rfl
  · exact mask_cross hc _

theorem cut_paired (hc : CrossClosed D) (h : bases D ⊆ Λ) :
    cut Λ Λ ⁻¹' boxClosed (boxMask Λ D) = paired D := by
  ext ω
  change ClosedOn (Finset.Subset.refl Λ) (boxMask Λ D) (Λ.restrict ω.2) ↔ _
  simp only [ClosedOn,siteMask_boxMask hc]
  constructor
  · intro hω x hx
    exact hω ⟨x,h hx⟩
  · intro hω x j
    by_cases hx : x.val ∈ bases D
    · exact hω x.val hx j
    · rw [mask_off hx,mask_off hx]

theorem measurableSet_paired (hc : CrossClosed D) : MeasurableSet (paired D) := by
  rw [← cut_paired hc (Finset.Subset.refl (bases D))]
  exact measurable_cut _ _ MeasurableSet.of_discrete

theorem switchTape_eq_turnTape (m : ℕ → Bool) (u : BondTape) : switchTape m u = turnTape m u := by
  apply congrArg (Sigma.mk (β := Tape) u.1)
  funext j
  simp only [flipFirst,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cut_reverse (Λ : Finset Site) (D : Finset Address) (ω : Network) :
    cut Λ Λ (reverse D ω) = boxTurn (boxMask Λ D) (cut Λ Λ ω) := by
  refine Prod.ext ?_ rfl
  funext e
  exact (switchTape_eq_turnTape (boxMask Λ D e) (ω.1 e.val)).symm

end Loop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
