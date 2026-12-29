module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Coin

/-! The orientation of each sign belongs to its source coordinate.
Pulling back signed arrays gives the inverse permutations of the
corresponding site and letter actions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open UniqueCFT.Report (Law)
open scoped Classical

structure Signed (I : Type) where
  perm : Equiv.Perm I
  flip : I → Bool

namespace Signed

variable {I D : Type}

def equiv (I : Type) : Signed I ≃ Equiv.Perm I × (I → Bool) where
  toFun g := (g.perm,g.flip)
  invFun g := ⟨g.1,g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype I] : Fintype (Signed I) := Fintype.ofEquiv _ (equiv I).symm

@[ext] theorem ext {g h : Signed I} (hp : g.perm = h.perm)
    (hf : ∀ i, g.flip i = h.flip i) : g = h :=
  (equiv I).injective (Prod.ext hp (funext hf))

instance : Group (Signed I) where
  one := ⟨1,fun _ => false⟩
  mul g h := ⟨g.perm*h.perm,fun i => h.flip i ^^ g.flip (h.perm i)⟩
  inv g := ⟨g.perm⁻¹,fun i => g.flip (g.perm⁻¹ i)⟩
  one_mul g := by
    refine ext ?_ ?_
    · exact one_mul g.perm
    intro i
    exact Bool.xor_false _
  mul_one g := by
    refine ext ?_ ?_
    · exact mul_one g.perm
    intro i
    exact Bool.false_xor _
  mul_assoc g h k := by
    refine ext ?_ ?_
    · exact mul_assoc g.perm h.perm k.perm
    intro i
    exact (Bool.xor_assoc _ _ _).symm
  inv_mul_cancel g := by
    refine ext ?_ ?_
    · exact inv_mul_cancel g.perm
    intro i
    change (g.flip i ^^ g.flip (g.perm⁻¹ (g.perm i))) = false
    rw [show g.perm⁻¹ (g.perm i) = i from g.perm.symm_apply_apply i,Bool.xor_self]

def twist (s : D → D) (b : Bool) (x : D) : D := if b then s x else x

theorem twist_twice {s : D → D} (hs : Function.Involutive s) (b c : Bool) (x : D) :
    twist s (b ^^ c) x = twist s b (twist s c x) := by
  cases b <;> cases c <;> simp only [twist,Bool.xor_false,Bool.false_xor,Bool.xor_self,
    Bool.false_eq_true,ite_false,ite_true,hs x]

def pull (g : Signed I) (s : D → D) (x : I → D) (i : I) :=
  twist s (g.flip i) (x (g.perm i))

theorem pull_one (s : D → D) (x : I → D) : (1 : Signed I).pull s x = x := rfl

theorem pull_mul {s : D → D} (hs : Function.Involutive s) (g h : Signed I) (x : I → D) :
    (g*h).pull s x = h.pull s (g.pull s x) :=
  funext fun _ => twist_twice hs _ _ _

def action (s : D → D) (hs : Function.Involutive s) : Signed I →* Equiv.Perm (I → D) where
  toFun g :=
    { toFun := (g⁻¹).pull s
      invFun := g.pull s
      left_inv x := by rw [← pull_mul hs,inv_mul_cancel,pull_one]
      right_inv x := by rw [← pull_mul hs,mul_inv_cancel,pull_one] }
  map_one' := by
    ext x i
    change ((1 : Signed I)⁻¹).pull s x i = x i
    rw [inv_one,pull_one]
  map_mul' g h := by
    refine Equiv.ext fun x => ?_
    change ((g*h)⁻¹).pull s x = (g⁻¹).pull s ((h⁻¹).pull s x)
    rw [mul_inv_rev,pull_mul hs]

theorem inverse_action (g : Signed I) (s : D → D) (hs : Function.Involutive s)
    (x : I → D) : (action s hs g).symm x = g.pull s x := rfl

def sign (g : Signed I) (i : I) : ℝ := if g.flip i then -1 else 1

theorem sign_sq (g : Signed I) (i : I) : g.sign i ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

def vector (g : Signed I) (x : I → ℝ) := g.pull Neg.neg x

theorem vector_apply (g : Signed I) (x : I → ℝ) (i : I) :
    g.vector x i = g.sign i * x (g.perm i) := by
  unfold vector pull twist sign
  split <;> simp only [neg_one_mul,one_mul]

theorem vector_zero (g : Signed I) : g.vector 0 = 0 := by
  funext i
  rw [vector_apply,Pi.zero_apply,mul_zero,Pi.zero_apply]

def pair (p : Equiv.Perm D) (g : Signed I) : Signed (D × I) :=
  ⟨Equiv.prodCongr p g.perm,fun i => g.flip i.2⟩

theorem pair_vector (p : Equiv.Perm D) (g : Signed I) (x : D × I → ℝ) (i : D × I) :
    (pair p g).vector x i = g.sign i.2 * x (p i.1,g.perm i.2) :=
  vector_apply _ _ _

def Compatible {A : Type} [Fintype A] (g : Signed I) (R : (I → ℝ) → Law A)
    (v : Equiv.Perm A) : Prop :=
  ∀ x a, (R (g.vector x)).mass (v.symm a) = (R x).mass a

end Signed

abbrev Space := Signed (Fin 3)
abbrev Spin := Signed (Fin 2)
abbrev Group3 := Space × Spin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
