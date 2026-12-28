module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Check
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Data

/-! A channel has four individual spins followed by one unbounded
spin range. On the latter, checking four dimension degrees at a time
limits the size of the kernel's reduction cache. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

theorem each_iff {f : ℕ → Bool} {k : ℕ} :
    each f k = true ↔ ∀ j < k, f j = true := by
  induction k with
  | zero => simp [each]
  | succ k ih => rw [each, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

def band (C : Table) (h L k : ℕ) : Bool :=
  each (fun n => each (fun u => each (fun v => positive (highCoeff C h L u v (k+n)))
    (12-u)) 12) 4

theorem high_of_bands {C : Table} {h L : ℕ}
    (h₀ : band C h L 0 = true) (h₄ : band C h L 4 = true) (h₈ : band C h L 8 = true) :
    checkHigh C h L = true := by
  apply each_iff.mpr
  intro j hj
  by_cases hj₀ : j < 4
  · simpa only [Nat.zero_add] using each_iff.mp h₀ j hj₀
  by_cases hj₄ : j < 8
  · have he := each_iff.mp h₄ (j-4) (by omega)
    rwa [show 4+(j-4) = j by omega] at he
  have he := each_iff.mp h₈ (j-8) (by omega)
  rwa [show 8+(j-8) = j by omega] at he

def low (d : ℕ) (g : Sector) (l : ℕ) : ℕ :=
  if l = 0 ∧ g = .singlet then d else 20 * (l+1)

def small (C : Table) (h d : ℕ) (g : Sector) (j : ℕ) : Bool :=
  let l := g.parity + 2*j
  checkFixed C h l (low d g l)

structure Checked (C : Table) (h d : ℕ) (g : Sector) : Prop where
  vacuum : g = .singlet → checkVacuum C h = true
  fixed : ∀ j < 4, small C h d g j = true
  high : checkHigh C h (8 + g.parity) = true

theorem four {f : ℕ → Bool} (h₀ : f 0 = true) (h₁ : f 1 = true)
    (h₂ : f 2 = true) (h₃ : f 3 = true) : ∀ j < 4, f j = true := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
