module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Rotation

/-!
# Reordering open pairs

The symmetry of the magnetic kernel is used only on distinct points.
An arbitrary spectator permutation extends by the identity on both
magnetic legs of every pair which is still to be opened.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Fixed.Shell.Visitor (labels points)
open Insertion.Radial (Index color dir coefficient)

variable {k m n : ℕ} {K : Kernel 2} {Δ B t : ℝ}

open Fixed.Construction.ContactGrid.Slice.Leg.Inner (liftPerm cons_perm)
open Expansion.Compact (Clear)

def exchange (m : ℕ) : Fin (m+4) → Fin (m+4) :=
  Fin.cons (0 : Fin (m+2)).succ.succ
    (Fin.cons (0 : Fin (m+1)).succ.succ.succ
      (Fin.cons 0 (Fin.cons (0 : Fin (m+3)).succ fun i : Fin m => i.succ.succ.succ.succ)))

theorem exchange_involutive (m : ℕ) : Function.Involutive (exchange m) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases <;> rfl

def exchangePerm (m : ℕ) : Equiv.Perm (Fin (m+4)) :=
  ⟨exchange m,exchange m,exchange_involutive m,exchange_involutive m⟩

theorem exchange_cons {α : Type} (a b c d : α) (y : Fin m → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d y))) : Fin (m+4) → α) ∘
      exchangePerm m = Fin.cons c (Fin.cons d (Fin.cons a (Fin.cons b y))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases <;> rfl

theorem split_permute (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (B : ℝ) (A : Fin k → Tensor) (x : Config 2 k) (w : Fin k → ℝ)
    (l : Fin m → Fin 2) (y : Config 2 m) (hy : Clear x w y)
    (e : Equiv.Perm (Fin m)) :
    split K Δ B k A x w m (l ∘ e) (y ∘ e) = split K Δ B k A x w m l y := by
  induction k generalizing m with
  | zero =>
    have h : Function.Injective y := hy
    have hp := Insertion.Radial.reindex hc l h e
    simpa only [split,Insertion.Radial.spin,magneticExtension_spin] using! hp
  | succ k ih =>
    rw [Clear] at hy
    rw [split, split]
    refine Finset.sum_congr rfl fun u _ => congrArg (coefficient Δ B (w 0) (A 0) u * ·) ?_
    have h := ih (Fin.tail A) (Fin.tail x) (Fin.tail w) (labels l u)
      (pair (w 0) (x 0,y) u) (hy u) (liftPerm (liftPerm e))
    simpa only [labels,pair,cons_perm] using h

theorem split_exchange (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (B : ℝ) (A : Fin k → Tensor) (x : Config 2 k) (w : Fin k → ℝ)
    (l : Fin m → Fin 2) (y : Config 2 m) (u v : Index) {r s : ℝ} {z o : Point 2}
    (hy : Clear x w (pair r (z,pair s (o,y) v) u)) :
    split K Δ B k A x w (m+4) (labels (labels l u) v) (pair s (o,pair r (z,y) u) v) =
    split K Δ B k A x w (m+4) (labels (labels l v) u) (pair r (z,pair s (o,y) v) u) := by
  have he := split_permute hc B A x w (labels (labels l v) u) _ hy (exchangePerm m)
  simpa only [labels,pair,exchange_cons] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
