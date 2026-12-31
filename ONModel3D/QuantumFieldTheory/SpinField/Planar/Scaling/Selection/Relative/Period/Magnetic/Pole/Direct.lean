module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Inverse

/-! The first surviving marked step gives an exact feedback equation for a direct word. At the last summand the inverse Gram pairing cancels the input template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open Network.Flow.Mark (Chain Book apply_vector)
open scoped Classical

variable {κ ι σ J X : Type} [CommRing J] [AddCommGroup X] [Module J X]
    (a : Chain κ J X) (O : X →ₗ[J] σ → J) (x : X)

def direct (n : ℕ) := O ((a.T^n) x)

variable [Fintype ι] (S : Matrix κ ι J)

def step (n : ℕ) : Matrix σ ι J :=
  Matrix.of fun i j => O (a.marked n (a.F (a.D (S *ᵥ Pi.single j 1)))) i

theorem step_apply (n : ℕ) (v : ι → J) :
    step a O S n *ᵥ v = O (a.marked n (a.F (a.D (S *ᵥ v)))) := by
  let T := O.comp ((a.marked n).comp (a.F.comp (a.D.comp S.mulVecLin)))
  change step a O S n *ᵥ v = T v
  rw [apply_vector T v]
  funext i
  rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

variable [Fintype κ] (P : Matrix ι κ J)

def row := P.mulVecLin.comp a.G

theorem input_exact (c : κ → J) : a.D (a.G (a.F c)) = c :=
  Print.of_product a.D a.gram (mul_eq_one_comm.mp (Book.entry_mul a.gram a.D a.right)) c

theorem direct_step (c : κ → J)
    (hs : ∀ n, S *ᵥ P *ᵥ a.row (a.F c) n = a.row (a.F c) n) (n : ℕ) :
    history (step a O S) (direct a (row a P) (a.F c)) (n+1) = direct a O (a.F c) (n+1) := by
  have he (k l) : step a O S k *ᵥ direct a (row a P) (a.F c) l =
      O (a.marked k (a.F (a.D (a.row (a.F c) l)))) := by
    change step a O S k *ᵥ (P *ᵥ a.row (a.F c) l) = _
    rw [step_apply,hs]
  simp only [history,he,Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self]
  have hc : a.D (a.row (a.F c) 0) = c := by
    rw [Chain.row,pow_zero]
    exact input_exact a c
  rw [hc,direct,a.unfold_step,map_add,map_sum,add_comm (O (a.marked n (a.F c)))]
  refine congrArg (· + O (a.marked n (a.F c))) (sum_congr rfl fun j hj => ?_)
  have h := Nat.sub_pos_of_lt (mem_range.mp hj)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hk,Chain.signal]

variable [Algebra ℝ J]

theorem direct_solves (c : κ → J)
    (hs : ∀ n, S *ᵥ P *ᵥ a.row (a.F c) n = a.row (a.F c) n) :
    Solves (step a O S) (direct a (row a P) (a.F c)) (direct a O (a.F c)) := by
  intro i μ
  unfold Near
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [direct_step a O S P c hs,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
