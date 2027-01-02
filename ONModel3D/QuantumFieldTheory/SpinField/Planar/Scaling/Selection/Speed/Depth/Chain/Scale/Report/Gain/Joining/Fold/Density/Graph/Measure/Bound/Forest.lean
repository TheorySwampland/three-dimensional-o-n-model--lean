module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Bound.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Length.Forest

/-! Count the actual nodes of the containment forest. The budget of each old branch is independent of the number of marks in any of its chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Bound

open Finset Network Network.Flow
open Flow.Mark (Book Space Leg token)
open WordJet (Direction)
open scoped Classical

variable {m n P : ℕ} {X Y : Space Direction} {O : Multiset Leg → Prop}

open Reconcile.Endpoint (length)
open Reconcile.Dynamic (dual state rule packet)
open Exterior.Measured.Restrict
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Diagram (Shape Branch Data)
open Diagram.Forest (subtree children roots)
open Flow.Mark.Tree (merge item)

variable {σ : Shape} {x : Data σ} {u : Branch σ → Space Direction}
    (he : F.ends = b.ends) (hf : Fit F)
    (hv : Diagram.Valid F.protect F.ratio.val x)
    (hu : ∀ i, u i = rule b L (dual b L) F.ratio (item x i)
      (merge F.protect F.ratio.val x u (some i)))
local notation "D₀" => 1 + length F
local notation "S₀" => subtree F.protect F.ratio.val x univ
local notation "R₀" => roots F.protect F.ratio.val x univ

include he hf hv hu

theorem branch (i : Branch σ) :
    Short (∑ _ ∈ S₀ i, (D₀)) (u i) := by
  have ha := one_lt_two.trans_le (Flow.Mark.Book.bound hf)
  have hb := hf.ratio
  suffices h : ∀ n, ∀ i : Branch σ, (S₀ i).card ≤ n →
      Short (∑ _ ∈ S₀ i, (D₀)) (u i) from h _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have hm : j ∈ S₀ j := Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact ((card_pos.mpr ⟨j,hm⟩).not_ge hj).elim
  | succ n ih =>
    intro j hj
    rw [hu j,← Diagram.Forest.sum_subtree hv ha hb (mem_univ j) (fun _ => D₀)]
    refine operation he (product ?_) _
    intro i hi
    exact ih i (Nat.le_of_lt_succ
      ((Diagram.Forest.child_subtree_card_lt ha hb hi).trans_le hj))

theorem forest :
    Short (Diagram.endpoints σ * (D₀)) (merge F.protect F.ratio.val x u none) := by
  have ha := one_lt_two.trans_le (Flow.Mark.Book.bound hf)
  have h := product (I := R₀) (d := fun i => ∑ _ ∈ S₀ i, (D₀)) (f := u)
    (fun i _ => branch he hf hv hu i)
  rw [Diagram.Forest.sum_roots_subtree hv ha hf.ratio univ (fun _ => D₀)] at h
  simpa only [sum_const,card_univ,smul_eq_mul,Diagram.Forest.card_branch,merge,Diagram.Forest.roots] using h

theorem stable (h : Agrees L L' O P)
    (hP : (Diagram.endpoints σ+2)*(D₀) ≤ P) (i : Branch σ) :
    u i = rule b L' (dual b L') F.ratio (item x i)
      (merge F.protect F.ratio.val x u (some i)) := by
  let d := fun i => ∑ _ ∈ S₀ i, (D₀)
  let I := children F.protect F.ratio.val x univ (some i)
  have ha := one_lt_two.trans_le (Flow.Mark.Book.bound hf)
  have hx := product (I := I) (d := d) (f := u) (fun j _ => branch he hf hv hu j)
  have hi : ∑ j ∈ I, d j ≤ Diagram.endpoints σ * (D₀) := by
    have ht : (D₀)+(∑ j ∈ I, d j) = d i :=
      Diagram.Forest.sum_subtree hv ha hf.ratio (mem_univ i) (fun _ => D₀)
    refine (Nat.le_add_left ..).trans (ht.le.trans ?_)
    rw [show d i = (S₀ i).card*(D₀) by simp [d]]
    apply Nat.mul_le_mul_right
    exact (card_le_univ _).trans_eq (Diagram.Forest.card_branch σ)
  rw [hu i]
  refine (same he h hx ?_ _).symm
  rw [Nat.add_mul] at hP
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Bound
end
