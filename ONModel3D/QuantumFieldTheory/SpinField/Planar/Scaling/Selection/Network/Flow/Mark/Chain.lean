module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Chain

/-! Open the first complementary cut in a finite chain. Both endpoints can be arbitrary vectors and forms, including previously inserted cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

variable {κ J X : Type} [CommRing J] [AddCommGroup X] [Module J X]

/-- Propagation, the two fixed sets of template words and their inverse pairing. -/
structure Chain (κ J X : Type) [CommRing J] [AddCommGroup X] [Module J X] where
  T : Module.End J X
  F : (κ → J) →ₗ[J] X
  G : X →ₗ[J] κ → J
  D : Module.End J (κ → J)
  right : ∀ y, G (F (D y)) = y

namespace Chain

variable (a : Chain κ J X)

def gram : Module.End J (κ → J) := a.G.comp a.F

def rest : Module.End J X := 1 - a.F.comp (a.D.comp a.G)

def marked (n : ℕ) : Module.End J X := Renew.marked a.T a.rest n

def step (n : ℕ) : Module.End J (κ → J) := (a.G.comp (a.marked n)).comp a.F

def edge (O : X →ₗ[J] J) (n : ℕ) : (κ → J) →ₗ[J] J := (O.comp (a.marked n)).comp a.F

def row (x : X) (n : ℕ) := a.G ((a.T^n) x)

def read (O : X →ₗ[J] J) (x : X) (n : ℕ) := O ((a.T^n) x)

/-- The constant term is excluded in the feedback. -/
def signal (x : X) : ℕ → κ → J
  | 0 => 0
  | n+1 => a.D (a.row x (n+1))

theorem unfold_step (x : X) (n : ℕ) :
    (a.T^(n+1)) x = a.marked n x +
      ∑ j ∈ Finset.range n, a.marked j (a.F (a.signal x (n-j))) := by
  have hm := Renew.recurrence_ring a.T a.rest n
  rw [show 1-a.rest = a.F.comp (a.D.comp a.G) from sub_sub_cancel _ _] at hm
  rw [hm,LinearMap.add_apply,LinearMap.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
  have hj' := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
  rw [hk,signal]
  rfl

theorem solve (x : X) (n : ℕ) :
    a.gram (a.signal x (n+1)) = a.G (a.marked n x) +
      ∑ j ∈ Finset.range n, a.step j (a.signal x (n-j)) := by
  rw [signal,gram,LinearMap.comp_apply,a.right,row,a.unfold_step,map_add,map_sum]
  rfl

theorem observe (O : X →ₗ[J] J) (x : X) (n : ℕ) :
    a.read O x (n+1) = O (a.marked n x) +
      ∑ j ∈ Finset.range n, a.edge O j (a.signal x (n-j)) := by
  rw [read,a.unfold_step,map_add,map_sum]
  rfl

theorem read_zero (O : X →ₗ[J] J) (x : X) : a.read O x 0 = O x := by
  rw [read,pow_zero]
  rfl

def weighted (c : J) : Chain κ J X := { a with T := c • a.T }

theorem weighted_power (c : J) (n : ℕ) (x : X) :
    ((a.weighted c).T^n) x = c^n • (a.T^n) x := by
  change ((c • a.T)^n) x = _
  rw [smul_pow,LinearMap.smul_apply]

theorem weighted_marked (c : J) (n : ℕ) (x : X) :
    (a.weighted c).marked n x = c^(n+1) • a.marked n x := by
  change ((c • a.T) * (a.rest * (c • a.T))^n) x = (c^(n+1) • a.marked n) x
  rw [mul_smul_comm,smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']
  rfl

end Chain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
