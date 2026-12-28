module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle

/-! Opposite pins in a cycle leave two independent open arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle

open StatisticalMechanics MeasureTheory
open FixedCenter.Large.Cylinder (integral_cons)
open LeeYang (prior)

abbrev Mid (n : ℕ) := Fin (n + 2 + (n + 2))

def opposite (n : ℕ) : Mid n := Fin.natAdd (n+2) (0 : Fin (n+2))

theorem opposite_ne (n : ℕ) : opposite n ≠ 0 := by
  intro he
  have hv := congrArg Fin.val he
  simp [opposite] at hv

variable {B : Finset Site} {n : ℕ}

theorem pin_append (x y : Pattern 2 B) (s t : Fin (n+2) → Pattern 2 B) :
    pin 0 x (pin (opposite n) y (Fin.append (m := n+2) (n := n+2) s t)) =
      Fin.append (m := n+2) (n := n+2) (pin 0 x s) (pin 0 y t) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hl : i.castAdd (n+2) ≠ opposite n := by
      intro he
      have hv := congrArg Fin.val he
      simp only [opposite, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv
      omega
    have hz : i.castAdd (n+2) = 0 ↔ i = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff (a := i), Fin.val_castAdd, Fin.val_zero, Fin.val_zero]
    simp only [pin, Fin.append_left, hl, ite_false, hz]
  · have hl : Fin.natAdd (n+2) i ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_zero] at hv
      omega
    have hz : Fin.natAdd (n+2) i = opposite n ↔ i = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff (a := i), opposite, Fin.val_natAdd, Fin.val_natAdd,
        Nat.add_right_inj]
    simp only [pin, Fin.append_right, hl, ite_false, hz]

theorem integral_tail (n : ℕ) (x y : Pattern 2 B) :
    (∫ s, arc x y (Fin.tail s)
      ∂Measure.pi fun _ : Fin (n+2) => prior ↥B 2) = arcZ n x y := by
  have hc : Continuous (fun s : Fin (n+2) → Pattern 2 B => arc x y (Fin.tail s)) :=
    (continuous_arc x y).comp (continuous_pi fun i => continuous_apply i.succ)
  rw [integral_cons _ hc]
  simp only [Fin.tail_cons, integral_const, probReal_univ, one_smul]
  rfl

theorem pin_head (x : Pattern 2 B) (s : Fin (n+2) → Pattern 2 B) :
    pin 0 x s = Fin.cons x (Fin.tail s) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [pin]
  · simp [pin, Fin.tail]

theorem loop_two (n : ℕ) (x y : Pattern 2 B) :
    (∫ s, loop (pin 0 x (pin (opposite n) y s))
      ∂Measure.pi fun _ : Mid n => prior ↥B 2) = arcZ n x y ^ 2 := by
  let F (s : Mid n → Pattern 2 B) := loop (pin 0 x (pin (opposite n) y s))
  have hc : Continuous F :=
    continuous_loop.comp ((continuous_pin _ _).comp (continuous_pin _ _))
  have he (s t : Fin (n+2) → Pattern 2 B) :
      F (Fin.append (m := n+2) (n := n+2) s t) =
        arc x y (Fin.tail s) * arc y x (Fin.tail t) := by
    unfold F
    rw [pin_append, pin_head, pin_head, loop_append]
  change (∫ s, F s ∂Measure.pi fun _ : Mid n => prior ↥B 2) = _
  rw [Cylinder.Slab.integral_append (m := n+2) (n := n+2) _ hc]
  simp only [he, integral_const_mul, integral_mul_const, integral_tail]
  rw [arcZ_symm n y x, sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle
end
