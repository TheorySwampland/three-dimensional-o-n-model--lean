module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-! The finite-difference stride is an integer division of the
available heat horizon. The reach condition is stable under each
displacement of at least the specified number of strides. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter

def stride (m : ℕ) (l : ℕ → ℕ) (i : ℕ) : ℕ := l i / (1048576*m)

def Far (u : Filter ℕ) (l : ℕ → ℕ) (N : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ᶠ i in u, N*l i ≤ 2097152*p i

theorem stride_eventually {u : Filter ℕ} {l : ℕ → ℕ} (hl : Tendsto l u atTop)
    {m : ℕ} (hm : 0 < m) :
    ∀ᶠ i in u, 0 < stride m l i ∧ 1048576 * stride m l i * m ≤ 2*l i ∧
      l i ≤ 2097152 * stride m l i * m := by
  let d := 1048576*m
  have hd : 0 < d := Nat.mul_pos (by decide) hm
  filter_upwards [hl.eventually (eventually_ge_atTop d)] with i hi
  have hq : 0 < l i/d := Nat.div_pos hi hd
  refine ⟨hq, ?_, ?_⟩
  · calc
      1048576 * stride m l i * m = (l i/d)*d := by
        dsimp only [stride,d]
        ac_rfl
      _ ≤ l i := Nat.div_mul_le_self _ _
      _ ≤ 2*l i := by omega
  · have hrem : l i % d < d := Nat.mod_lt _ hd
    have hqd : d ≤ d * (l i/d) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (by omega : 1 ≤ l i/d)
    calc
      l i = l i % d + d * (l i/d) := (Nat.mod_add_div _ _).symm
      _ ≤ 2 * (d * (l i/d)) := by omega
      _ = 2097152 * stride m l i * m := by
        change 2 * ((1048576*m) * (l i/(1048576*m))) =
          (2*1048576) * (l i/(1048576*m)) * m
        ac_rfl

theorem far_zero (u : Filter ℕ) (l : ℕ → ℕ) : Far u l 0 0 := by
  exact .of_forall (fun _ => by simp)

theorem far_step {u : Filter ℕ} {l : ℕ → ℕ} (hl : Tendsto l u atTop) {m N : ℕ}
    (hm : 0 < m) {p : ℕ → ℕ} (hp : Far u l N p) (a : ℕ) (ha : m ≤ a) :
    Far u l (N+1) (a • stride m l + p) := by
  unfold Far at hp ⊢
  filter_upwards [hp,stride_eventually hl hm] with i hpi hi
  rw [Nat.add_mul, Nat.one_mul]
  calc
    N*l i+l i ≤ 2097152*p i+2097152*stride m l i*m := Nat.add_le_add hpi hi.2.2
    _ ≤ 2097152*p i+2097152*stride m l i*a :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _
    _ = 2097152 * ((a • stride m l + p) i) := by
      simp only [Pi.add_apply,Pi.smul_apply,Nat.nsmul_eq_mul,Nat.mul_add]
      ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
