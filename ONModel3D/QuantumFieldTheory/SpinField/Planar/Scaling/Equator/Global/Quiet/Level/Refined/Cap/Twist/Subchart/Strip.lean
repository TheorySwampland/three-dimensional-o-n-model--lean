module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Tile

/-! On the restricted support identical tile sets give identical
grid labels. Different maximal labels on the two charts merely
append zero terms to the strip sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Finset
open Refined.Valuation (Strips Grid)

variable {ι : Type} [DecidableEq ι] {p q : Strips ι}
    {f g : Finset ι → ℝ} {S X : Finset ι}

theorem pad (p : Strips ι) (f : Finset ι → ℝ) (S : Finset ι) {m : ℕ} (h : p.last ≤ m) :
    p.project f S =
      f (p.level 0 S) + ∑ k ∈ range m, (f (p.two k S) - f (p.level k S)) := by
  refine congrArg (fun x => f (p.level 0 S) + x) (sum_subset (range_mono h) ?_)
  intro k _ hk
  have hv := Nat.le_of_not_lt (fun he => hk (mem_range.mpr he))
  have hl : p.level (k+1) S = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro i hi
    have hh : p.label i = k+1 := (mem_filter.mp hi).2
    have hm := p.bounded i
    omega
  rw [Strips.two,hl,union_empty,sub_self]

theorem project (h : ∀ i ∈ X, p.label i = q.label i)
    (he : ∀ S ⊆ X, f S = g S) (hs : S ⊆ X) :
    p.project f S = q.project g S := by
  have ht (k : ℕ) : p.level k S = q.level k S :=
    filter_congr fun i hi => by rw [h i (hs hi)]
  have hl (k : ℕ) : q.level k S ⊆ X := (filter_subset _ _).trans hs
  have hv (k : ℕ) : q.two k S ⊆ X := union_subset (hl k) (hl (k+1))
  rw [pad p f S (le_max_left p.last q.last),pad q g S (le_max_right p.last q.last),
    ht,he _ (hl 0)]
  refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
  rw [show p.two k S = q.two k S by rw [Strips.two,ht,ht]; rfl,ht,he _ (hv k),he _ (hl k)]

variable [Fintype ι] {D L : ι → Set ℂ}

omit [DecidableEq ι] in
theorem label (a : ℝ) (c : ℂ) (h : ∀ i ∈ X, D i = L i) (i : ι) (hi : i ∈ X) :
    (Cell.strip D c a).label i = (Cell.strip L c a).label i := by
  change Cell.label D c a i = Cell.label L c a i
  unfold Cell.label Cell.anchor
  rw [h i hi]

theorem energy (a : ℝ) (h : ∀ i ∈ X, D i = L i) (f : Finset ι → ℝ) (hs : S ⊆ X) :
    (Cell.grid D a).energy f S = (Cell.grid L a).energy f S := by
  unfold Grid.energy
  rw [Pi.sub_apply,Pi.sub_apply]
  exact congrArg (f S - ·) (project (label a 0 h) (fun _ hu => project (label a 6 h)
    (fun _ hv => project (label a (6*Complex.I) h) (fun _ _ => rfl) hv) hu) hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
