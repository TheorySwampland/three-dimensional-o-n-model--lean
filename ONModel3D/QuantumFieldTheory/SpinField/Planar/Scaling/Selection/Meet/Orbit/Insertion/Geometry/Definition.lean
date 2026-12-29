module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry

/-! A shell is assigned to an insertion center before its local
test is expanded. Each empty shell comes with two intermediate
radii to absorb the support of any retained layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Geometry

open StatisticalMechanics Filter
open Recovery.Layer.Band.Tree (combine)
open scoped Classical

def scale (k n : ℕ) := n/(8*(k+1)+8)

variable {k : ℕ}

def near (i : Fin (k+1)) (n : ℕ) := (6*i.val+4)*scale k n

def far (i : Fin (k+1)) (n : ℕ) := (6*i.val+5)*scale k n

def flag (m : ℕ) (i : Fin (k+1)) (n : ℕ) (x : Site) : Prop :=
  x ∈ box (combine ((6*i.val+6)*scale k n) m) \ box (combine ((6*i.val+3)*scale k n) m)

def sites (m n l : ℕ) (R : Finset (Fin (k+1))) :=
  (box (combine l m)).filter (fun x => ∀ i ∈ R, ¬ flag m i n x)

def inner (m n : ℕ) (R : Finset (Fin (k+1))) (i : Fin (k+1)) :=
  sites m n ((6*i.val+3)*scale k n) R

def outer (m n l : ℕ) (R : Finset (Fin (k+1))) (i : Fin (k+1)) :=
  sites m n l R \ inner m n R i

theorem positive (k : ℕ) : ∃ D : ℕ, ∀ n, n ≤ D * (scale k n + 1) := by
  refine ⟨8*(k+1)+8,fun n => ?_⟩
  exact (Nat.div_lt_iff_lt_mul (by omega)).mp
    (show n/(8*(k+1)+8) < scale k n + 1 from Nat.lt_succ_self _) |>.le.trans_eq (mul_comm ..)

theorem grows (k : ℕ) : Tendsto (scale k) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a*(8*(k+1)+8))] with n hn
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hn

theorem empty (m k n l : ℕ) :
    sites m n l (∅ : Finset (Fin (k+1))) = box (combine l m) := by
  simp [sites]

theorem subset (m n l : ℕ) (R : Finset (Fin (k+1))) :
    sites m n l R ⊆ box (combine l m) := Finset.filter_subset _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Geometry
end
