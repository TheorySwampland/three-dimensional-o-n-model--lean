module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Marginal

/-! Signed permutations act on the two private bits. Equality of
their masses is propagated by independent sampling followed by a
covariant rule. No action on the other letters is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open UniqueCFT.Report (Law)

structure Color where
  perm : Equiv.Perm (Fin 2)
  negative : Fin 2 → Bool

namespace Color

variable (g : Color)

def value (j : Fin 2) (x : ℝ) := if g.negative j then -x else x

def act (u : Fin 2 → ℝ) (j : Fin 2) := g.value j (u (g.perm j))

def bits : Equiv.Perm Bits where
  toFun b j := if g.negative j then !(b (g.perm j)) else b (g.perm j)
  invFun b j := if g.negative (g.perm.symm j) then !(b (g.perm.symm j)) else b (g.perm.symm j)
  left_inv b := by
    funext j
    simp only [Equiv.apply_symm_apply]
    cases g.negative (g.perm.symm j) <;> simp
  right_inv b := by
    funext j
    simp only [Equiv.symm_apply_apply]
    cases g.negative j <;> simp

theorem sign_bits (b : Bits) (j : Fin 2) :
    sign (g.bits b j) = g.value j (sign (b (g.perm j))) := by
  simp only [bits,Equiv.coe_fn_mk,value]
  cases g.negative j <;> cases b (g.perm j) <;> simp [sign]

theorem value_sq (j : Fin 2) (x : ℝ) : g.value j x ^ 2 = x ^ 2 := by
  unfold value
  split <;> simp

theorem value_div (j : Fin 2) (x y : ℝ) : g.value j x / y = g.value j (x/y) := by
  unfold value
  split <;> simp [neg_div]

def Carries (p q : Law Bits) : Prop := ∀ b, q.mass (g.bits b) = p.mass b

theorem carries_law (e : Gain) (t : ℝ) (u : Fin 2 → ℝ) :
    g.Carries (e.law t u) (e.law t (g.act u)) := by
  intro b
  simp only [Gain.law,Law.array]
  rw [← Equiv.prod_comp g.perm (fun j => (e.coin (t * u j)).mass (b j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [act,value,bits,Equiv.coe_fn_mk]
  cases g.negative j <;> simp [Gain.coin_flip]

variable {g : Color} {p q : Law Bits}

theorem Carries.mean (h : g.Carries p q) (j : Fin 2) :
    q.mean (fun b => sign (b j)) =
      g.value j (p.mean (fun b => sign (b (g.perm j)))) := by
  rw [Law.mean,← Equiv.sum_comp g.bits]
  simp only [h _,sign_bits,value]
  cases g.negative j <;> simp [Law.mean,Finset.sum_neg_distrib]

theorem Carries.bind {I : Type} [Fintype I] [DecidableEq I]
    {P Q : I → Law Bits} {T : (I → Bits) → Law Bits}
    (h : ∀ i, g.Carries (P i) (Q i)) (ht : ∀ y, g.Carries (T y) (T (fun i => g.bits (y i)))) :
    g.Carries ((Law.array P).bind T) ((Law.array Q).bind T) := by
  intro b
  let e := Equiv.arrowCongr (Equiv.refl I) g.bits
  rw [Law.bind_mass,Law.mean,← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) ?_ (ht y b)
  exact Finset.prod_congr rfl fun i _ => h i (y i)

end Color
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
