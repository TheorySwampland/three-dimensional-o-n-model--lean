module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Flow

/-! The one-pair case of the simultaneous splitting. Reindexing puts the two
ends before all spectators, with the same order and the same strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology

variable {K : Kernel 2} {G : Mixed} {Δ B : ℝ} {n : ℕ}

private theorem kernel_cast (K : Kernel 2) {a b : ℕ} (h : a = b) (l : Fin b → Fin 2)
    (x : Config 2 b) : K b l x = K a (l ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst h
  rfl

private theorem mixed_cast (G : Mixed) {a b : ℕ} (h : a = b) (l : Fin b → Label)
    (x : Config 2 b) : G b l x = G a (l ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst h
  rfl

private theorem append_one {α : Type} (a : Fin 1 → α) (y : Fin n → α) :
    Fin.append a y ∘ Fin.cast (Nat.add_comm n 1) = Fin.cons (a 0) y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Fin.append_left a y 0
  · have h : Fin.cast (Nat.add_comm n 1) j.succ = Fin.natAdd 1 j := by
      apply Fin.ext
      simp [Nat.add_comm]
    rw [Function.comp_apply, h, Fin.append_right, Fin.cons_succ]

private theorem append_pair {α : Type} (a b : Fin 1 → α) (y : Fin n → α)
    (h : n + 2 = 1 + (1 + n)) :
    Fin.append a (Fin.append b y) ∘ Fin.cast h = Fin.cons (a 0) (Fin.cons (b 0) y) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact Fin.append_left a _ 0
  · have he : Fin.cast h (Fin.succ 0) = Fin.natAdd 1 (Fin.castAdd n 0) := by
      apply Fin.ext
      simp
    rw [Function.comp_apply, he, Fin.append_right, Fin.append_left, Fin.cons_succ,
      Fin.cons_zero]
  · have he : Fin.cast h k.succ.succ = Fin.natAdd 1 (Fin.natAdd 1 k) := by
      apply Fin.ext
      simp
      omega
    rw [Function.comp_apply, he, Fin.append_right, Fin.append_right, Fin.cons_succ,
      Fin.cons_succ]

/-- One term of the simultaneous splitting is the oriented pair. -/
theorem spinPair_single (K : Kernel 2) (Δ B : ℝ) (v : Point 2) (h : Spacing)
    (l : Fin n → Fin 2) (p : Point 2) (y : Config 2 n) :
    spinPairKernel K Δ B ![v] ![h] l (Fin.append ![p] y) = pair K Δ B h.val v p l y := by
  have hn : n + 2 = 1 + (1 + n) := by omega
  have hw (i j : Fin 2) (a b : Fin 1 → Point 2) :
      K (1 + (1 + n)) (Fin.append (fun _ => i) (Fin.append (fun _ => j) l))
        (Fin.append a (Fin.append b y)) =
      K (n + 2) (word i j l) (Fin.cons (a 0) (Fin.cons (b 0) y)) := by
    refine (kernel_cast K hn _ _).trans ?_
    exact congrArg₂ (K (n + 2)) (append_pair (fun _ => i) (fun _ => j) l hn)
      (append_pair a b y hn)
  have hs : (fun i => Fin.append ![p] y (Fin.natAdd 1 i)) = y :=
    funext fun i => Fin.append_right _ _ i
  have hp (i : Fin 1) : Fin.append ![p] y (Fin.castAdd n i) = p := by
    rw [Fin.append_left, Subsingleton.elim i 0]
    rfl
  unfold spinPairKernel
  simp only [hs, hp]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  have ht := hw 0 1 (fun i => p - (![h] i).val • (![v] : Fin 1 → Point 2) i)
    (fun i => p + (![h] i).val • (![v] : Fin 1 → Point 2) i)
  have hf := hw 1 0 (fun i => p - (![h] i).val • (![v] : Fin 1 → Point 2) i)
    (fun i => p + (![h] i).val • (![v] : Fin 1 → Point 2) i)
  simp only [Fin.prod_univ_one]
  change (2 * h.val) ^ (2 * Δ - 2) / (8 * Real.pi * B) *
    (orientation 0 1 * K (1 + (1 + n)) _ _ + orientation 1 0 * K (1 + (1 + n)) _ _) = _
  have h₀ : orientation 0 1 = 1 := by simp [orientation]
  have h₁ : orientation 1 0 = -1 := by simp [orientation]
  rw [h₀, h₁, one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact congrArg₂ (fun a b => (2 * h.val) ^ (2 * Δ - 2) / (8 * Real.pi * B) * (a - b)) ht hf

theorem polarized_single (G : Mixed) (v : Point 2) (l : Fin n → Fin 2) (p : Point 2)
    (y : Config 2 n) :
    polarizedKernel G ![v] l (Fin.append ![p] y) = flow G v l p y := by
  unfold polarizedKernel flow
  rw [mixed_cast G (Nat.add_comm n 1), append_one, append_one]
  rfl

theorem continuumPair_eq (K : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2) (v : Point 2)
    (h : Spacing) (x : Config 2 (n + 1)) :
    Lattice.PointSplitting.continuumPair K Δ B l v h x =
      pair K Δ B h.val v (x 0) l (Fin.tail x) :=
  spinPair_single K Δ B v h l (x 0) (Fin.tail x)

theorem density_eq (G : Mixed) (l : Fin n → Fin 2) (v : Point 2) (x : Config 2 (n + 1)) :
    Lattice.PointSplitting.density G l v x = flow G v l (x 0) (Fin.tail x) := by
  rw [flow, Fin.cons_self_tail]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
