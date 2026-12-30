module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Merge
public import UniqueCFT.Lattice.Report.Law

/-! A tower of independent private channels on nested cubes.
Drawing the initial letters independently can be absorbed into the
bottom channel without changing any later channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open Recovery.Layer.Band.Tree (combine combine_assoc grid group)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {F X A B : Type} [Fintype A] [Fintype B] {n g : ℕ}

def span (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => combine 1 (span n k)

theorem span_eq (n k : ℕ) : span n k = combine (tri k) n := by
  induction k with
  | zero => simp [span,tri,combine]
  | succ k ih => rw [span,tri,ih,combine_assoc]

theorem span_tri (j k : ℕ) : span (tri j) k = tri (k+j) := by rw [span_eq,tri_add]

def collect (g : ℕ) (K : Word F n → Law A) (w : Word F (combine g n)) : Law (Word A g) :=
  Law.array fun d => K (group F g n w d)

def update (K : Word F n → Law A) (J : Word A g → Law B)
    (w : Word F (combine g n)) : Law B := (collect g K w).bind J

def grow (K : Word F n → Law A) (J : Word A 1 → Law A) :
    ∀ k : ℕ, Word F (span n k) → Law A
  | 0 => K
  | k+1 => update (grow K J k) J

variable [Fintype F]

theorem arranged (p : Word (Law F) (combine g n)) (w : Word F (combine g n)) :
    (Law.array p).mass w =
      (Law.array fun d => Law.array (group (Law F) g n p d)).mass (group F g n w) := by
  have h := Fintype.prod_equiv (grid g n)
    (fun z => (p (grid g n z)).mass (w (grid g n z)))
    (fun z => (p z).mass (w z)) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at h
  exact h.symm

theorem collect_bind (p : Word (Law F) (combine g n)) (K : Word F n → Law A) :
    (Law.array p).bind (collect g K) =
      Law.array (fun d => (Law.array (group (Law F) g n p d)).bind K) := by
  rw [← Law.array_bind (fun d => Law.array (group (Law F) g n p d)) (fun _ => K)]
  ext y
  exact Fintype.sum_equiv (group F g n) _ _ fun w =>
    congrArg (· * (collect g K w).mass y) (arranged p w)

def input (p : X → Law F) (K : Word F n → Law A) (x : Word X n) : Law A :=
  (Law.array fun d => p (x d)).bind K

theorem input_update (p : X → Law F) (K : Word F n → Law A) (J : Word A g → Law B) :
    input p (update K J) = update (input p K) J := by
  funext x
  change (Law.array fun d => p (x d)).bind (fun w => (collect g K w).bind J) = _
  rw [← Law.bind_assoc,collect_bind]
  rfl

theorem input_grow (p : X → Law F) (K : Word F n → Law A) (J : Word A 1 → Law A) (k : ℕ) :
    input p (grow K J k) = grow (input p K) J k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change input p (update (grow K J k) J) = update (grow (input p K) J k) J
    rw [input_update,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
