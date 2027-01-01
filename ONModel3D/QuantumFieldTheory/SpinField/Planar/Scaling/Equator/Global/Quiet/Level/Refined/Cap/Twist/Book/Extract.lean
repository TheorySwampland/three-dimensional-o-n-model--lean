module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Book.Build

/-! Recover the two-level signed total from the finite table of
complex coefficients after applying the common readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book

open Finset

variable {k N : ℕ} {v : Index k N → ℂ}

def leaf (v : Index k N → ℂ) (j : ℕ) :=
  if h : j < count k N then v (.inr (.inl ⟨j,h⟩)) else 0

def cost (v : Index k N → ℂ) (n j : ℕ) :=
  if h : n ≤ N ∧ j < count k n then v (.inr (.inr ⟨⟨n,Nat.lt_succ_of_le h.1⟩,⟨j,h.2⟩⟩))
  else 0

theorem expand (v : Index k N → ℂ) (i : Index k N) :
    entry (v (.inl false)) (v (.inl true)) (leaf v) (cost v) i = v i := by
  rcases i with (i|j|⟨n,j⟩)
  · cases i <;> rfl
  · rw [entry,leaf,dite_eq_left j.isLt]
  rw [entry,cost,dite_eq_left (show n.val ≤ N ∧ j.val < count k n.val from
    ⟨Nat.le_of_lt_succ n.isLt,j.isLt⟩)]

theorem extract (h : ∑ i, (sign i : ℂ) * v i = 0) :
    v (.inl true) - v (.inl false) = total k N (leaf v) (cost v) := by
  have he := sum k N (v (.inl false)) (v (.inl true)) (leaf v) (cost v)
  simp only [expand,← Complex.coe_smul,smul_eq_mul] at he
  exact sub_eq_zero.mp (he.symm.trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book
end
