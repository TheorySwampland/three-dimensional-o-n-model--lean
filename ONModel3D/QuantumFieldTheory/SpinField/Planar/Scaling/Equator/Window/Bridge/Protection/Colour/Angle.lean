module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMoment

/-! Regroup the edge expansion by sites, retaining both ends of
every edge. The vertex variables are the two signed coordinates
scaled by the same square root of the remaining radius budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (Graph)

variable {I E : Type} (g : Graph I E) (q : I → ℝ)

def argument (η : I → Spin 2) (c : Fin 2) (e : E) : ℝ :=
  g.weaken q e * ((η (g.left e)).val c * (η (g.right e)).val c)

def coord (q : ℝ) (c : Fin 2) (s : Spin 2) : ℝ := Real.sqrt q * s.val c

def localPower (q : ℝ) (a b : ℕ) (s : Spin 2) : ℝ :=
  coord q 0 s ^ a * coord q 1 s ^ b

variable [Fintype E]

def term (n : Config E) (η : I → Spin 2) : ℝ :=
  ∏ c, ∏ e, argument g q η c e ^ (n c e) / (Nat.factorial (n c e) : ℝ)

def base (n : Config E) : ℝ :=
  ∏ c, ∏ e, (g.coupling e)^(n c e) / (Nat.factorial (n c e) : ℝ)

theorem base_nonneg (n : Config E) : 0 ≤ base g n :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun e _ =>
    div_nonneg (pow_nonneg (g.nonneg e) _) (Nat.cast_nonneg _)

variable [Fintype I] [DecidableEq I]

theorem degree_prod (n : E → ℕ) (f : I → ℝ) :
    (∏ x, f x ^ d g n x) = ∏ e, (f (g.left e) * f (g.right e)) ^ n e := by
  simp only [d,← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [pow_add,Finset.prod_mul_distrib,pow_ite,pow_zero,
    Finset.prod_ite_eq,Finset.mem_univ,ite_true,mul_pow]

theorem term_eq (n : Config E) (η : I → Spin 2) :
    term g q n η = base g n * ∏ x, localPower (q x) (d g (n 0) x) (d g (n 1) x) (η x) := by
  have hc (c : Fin 2) :
      (∏ e, argument g q η c e ^ n c e / (Nat.factorial (n c e) : ℝ)) =
      (∏ e, g.coupling e ^ n c e / (Nat.factorial (n c e) : ℝ)) *
        ∏ x, coord (q x) c (η x) ^ d g (n c) x := by
    rw [degree_prod g (n c) (fun x => coord (q x) c (η x)),← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [argument,Graph.weaken,coord,mul_pow]
    ring
  simp only [term,base,Fin.prod_univ_two,hc,localPower,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
