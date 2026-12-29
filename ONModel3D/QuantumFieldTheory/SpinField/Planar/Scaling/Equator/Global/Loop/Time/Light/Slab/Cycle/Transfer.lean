module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Definition
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! # Periodic partition weights from the angular transfer matrix -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle

open Kernel
open scoped InnerProductSpace

theorem bond_half_mul (β : ℝ) (s t : Spin 2) :
    bond (β/2) s t * bond (β/2) s t = bond β s t := by
  rw [bond, bond, ← Real.exp_add]
  congr 1
  ring

variable {B σ : Type*} [Fintype B] (β : ℝ) (S : σ → Spin 2) (a b : B → B)

/-- The two half weights of a layer give its full horizontal interaction. -/
theorem half_mul_half (x : B → σ) :
    half β S a b x * half β S a b x =
      ∏ i, bond β (S (x i)) (S (x (a i))) * bond β (S (x i)) (S (x (b i))) := by
  rw [half, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, bond_half_mul, bond_half_mul]

variable [DecidableEq B] [Fintype σ] {n : ℕ} [NeZero n]

/-- Each path has the uniform configuration weight times its full bond product. -/
theorem transfer_path (x : ZMod n → B → σ) :
    (∏ t, transfer β S a b (x t) (x (t+1))) =
      (Fintype.card (ZMod n → B → σ) : ℝ)⁻¹ *
        ∏ t, ∏ i, bond β (S (x t i)) (S (x t (a i))) *
          bond β (S (x t i)) (S (x t (b i))) * bond β (S (x t i)) (S (x (t+1) i)) := by
  let H (t : ZMod n) := half β S a b (x t)
  let V (t : ZMod n) := vertical β S (x t) (x (t+1))
  let c : ℝ := (Fintype.card (B → σ) : ℝ)⁻¹
  have hshift : (∏ t : ZMod n, H (t+1)) = ∏ t, H t :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) H
  have hcard : (∏ _ : ZMod n, c) = (Fintype.card (ZMod n → B → σ) : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
    exact inv_pow _ _
  have hweight (t : ZMod n) : H t * H t * V t =
      ∏ i, bond β (S (x t i)) (S (x t (a i))) *
        bond β (S (x t i)) (S (x t (b i))) * bond β (S (x t i)) (S (x (t+1) i)) := by
    change half β S a b (x t) * half β S a b (x t) * vertical β S (x t) (x (t+1)) = _
    rw [half_mul_half, vertical, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ t : ZMod n, c * (H t * V t * H (t+1)) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      unfold transfer
      change _ * (H t * V t * H (t+1)) = c * (H t * V t * H (t+1))
      congr 1
      dsimp only [c]
      let F : Fintype (B → σ) := by
        letI : DecidableEq B := Classical.decEq B
        exact inferInstance
      let G : Fintype (B → σ) := Pi.instFintype
      change ((@Fintype.card (B → σ) F : ℝ)⁻¹) = ((@Fintype.card (B → σ) G : ℝ)⁻¹)
      exact congrArg (fun k : ℕ => (k : ℝ)⁻¹)
        (@Fintype.card_congr (B → σ) (B → σ) F G (Equiv.refl (B → σ)))
    _ = (∏ _ : ZMod n, c) * ((∏ t, H t) * (∏ t, V t) * (∏ t : ZMod n, H (t+1))) := by
      simp only [Finset.prod_mul_distrib]
    _ = (Fintype.card (ZMod n → B → σ) : ℝ)⁻¹ * ∏ t, H t * H t * V t := by
      rw [hcard, hshift]
      simp only [Finset.prod_mul_distrib]
      rw [mul_right_comm (∏ t, H t)]
    _ = _ := by simp only [hweight]

variable [DecidableEq σ]

/-- The partition function for three periodic families of bonds is the trace of
the normalized transfer matrix raised to the number of layers. -/
theorem trace_transfer :
    Matrix.trace ((transfer β S a b).map Complex.ofReal ^ n) =
      (((Fintype.card (ZMod n → B → σ) : ℝ)⁻¹ *
        ∑ x : ZMod n → B → σ, ∏ t, ∏ i,
          bond β (S (x t i)) (S (x t (a i))) *
          bond β (S (x t i)) (S (x t (b i))) *
          bond β (S (x t i)) (S (x (t+1) i)) : ℝ) : ℂ) := by
  let K := (transfer β S a b).map Complex.ofReal
  change Matrix.trace (K^n) = _
  rw [← word_const (n := n) K, trace_word, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∏ t, ((transfer β S a b (x t) (x (t+1)) : ℝ) : ℂ)) = _
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, transfer_path]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle
end
