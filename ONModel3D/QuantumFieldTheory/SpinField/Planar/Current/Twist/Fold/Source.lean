module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold.Edge

/-! Collecting the bonds incident to pinned spins gives an explicit
site field on the original graph. Its total strength and the constant
terms together are exactly the interaction removed at the pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold

open StatisticalMechanics PhaseDiagram XY
open FixedCenter.Large.Plane (shifted tableWeight charge)

variable {V E : Type} [Fintype E] [DecidableEq V]

def load (u : E → V) (A : E → ℝ) (x : V) : ℝ :=
  ∑ e, if u e = x then A e else 0

theorem load_mono (u : E → V) {A B : E → ℝ} (h : ∀ e, A e ≤ B e) (x : V) :
    load u A x ≤ load u B x :=
  Finset.sum_le_sum fun e _ => by split; exacts [h e,le_rfl]

variable (G : NonGaussian.Bridge.Graph V E) (s : V → Option Bool)

def field : V → ℝ := load G.left (fromLeft G s) + load G.right (fromRight G s)

theorem field_nonneg (x : V) : 0 ≤ field G s x :=
  add_nonneg (Finset.sum_nonneg fun e _ => ite_nonneg (left_bounds G s e).1 le_rfl)
    (Finset.sum_nonneg fun e _ => ite_nonneg (right_bounds G s e).1 le_rfl)

def loss : ℝ := ∑ e, (G.coupling e - active G s e)

variable [Fintype V]

theorem load_sum (u : E → V) (A : E → ℝ) : ∑ x, load u A x = ∑ e, A e := by
  simp only [load]
  rw [Finset.sum_comm]
  simp

theorem load_weight (u : E → V) (A : E → ℝ) (F : V → ℂ) :
    ∑ x, (load u A x : ℂ) * F x = ∑ e, (A e : ℂ) * F (u e) := by
  simp only [load,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite Complex.ofReal,ite_mul]

theorem loss_eq : loss G s = (∑ x, field G s x) + ∑ e, constant G s e := by
  simp only [field,Pi.add_apply,Finset.sum_add_distrib,load_sum,loss]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [decompose G s e]
  ring

theorem field_sum_le : ∑ x, field G s x ≤ loss G s := by
  rw [loss_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => ite_nonneg (G.nonneg e) le_rfl)

variable {G s} {b : E → ℝ} {φ : V → ℝ}

theorem weight_eq (h : Compatible G s b φ) (z : V → Circle) :
    tableWeight (reduced G s) G.coupling b z =
      Real.exp (∑ e, constant G s e) *
      tableWeight (charge G.left G.right)
        (Sum.elim (active G s) (field G s))
        (Sum.elim (Susceptibility.Leg.gradient G.left G.right φ) 0) z := by
  rw [tableWeight,tableWeight,Complex.ofReal_exp,← Complex.exp_add,
    Complex.ofReal_sum,Fintype.sum_sum_type]
  refine congrArg Complex.exp ?_
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => edge h e z)
  rw [hs]
  simp only [charge,Sum.elim_inr,Sum.elim_inl,Pi.zero_apply,field,Pi.add_apply,
    Complex.ofReal_add,add_mul,Finset.sum_add_distrib,
    load_weight _ _ (fun x => shifted (evaluation x) 0 z)]
  simp only [NonGaussian.Bridge.Graph.charge,Susceptibility.Leg.gradient]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold
end
