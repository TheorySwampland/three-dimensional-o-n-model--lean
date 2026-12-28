module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Path

/-! Cut the cycle at a single pin, or at opposite pins. The latter
integral is the square of a single open path integral, since reversal
preserves the product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle

open StatisticalMechanics MeasureTheory Filter
open FixedCenter.Large.Cylinder (path path_cons integral_cons)
open LeeYang (prior)

variable {B : Finset Site} {m n : ℕ}

def loop (s : Fin (m+1) → Pattern 2 B) : ℝ :=
  ∏ j, realLink B (s j, s (j+1))

theorem continuous_loop : Continuous (loop (B := B) (m := m)) :=
  continuous_finsetProd _ fun j _ => (realLink B).continuous.comp
    ((continuous_apply j).prodMk (continuous_apply (j+1)))

theorem loop_path (s : Fin (m+1) → Pattern 2 B) :
    loop s = path (realLink B) s * realLink B (s (Fin.last m), s 0) := by
  rw [loop, Fin.prod_univ_castSucc, Fin.last_add_one, path]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
  rw [Fin.coeSucc_eq_succ]

theorem path_append (s : Fin (m+1) → Pattern 2 B) (t : Fin (n+1) → Pattern 2 B) :
    path (n := m+1+n) (realLink B) (Fin.append (m := m+1) (n := n+1) s t) =
      path (realLink B) s * realLink B (s (Fin.last m), t 0) * path (realLink B) t := by
  unfold path
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) ?_)
    (Finset.prod_congr rfl fun j _ => ?_)
  · change realLink B (Fin.append (m := m+1) (n := n+1) s t (j.castSucc.castAdd (n+1)),
      Fin.append (m := m+1) (n := n+1) s t (j.succ.castAdd (n+1))) = _
    rw [Fin.append_left, Fin.append_left]
  · change realLink B (Fin.append (m := m+1) (n := n+1) s t ((Fin.last m).castAdd (n+1)),
      Fin.append (m := m+1) (n := n+1) s t (Fin.natAdd (m+1) (0 : Fin (n+1)))) = _
    rw [Fin.append_left, Fin.append_right]
  · change realLink B (Fin.append (m := m+1) (n := n+1) s t (Fin.natAdd (m+1) j.castSucc),
      Fin.append (m := m+1) (n := n+1) s t (Fin.natAdd (m+1) j.succ)) = _
    rw [Fin.append_right, Fin.append_right]

theorem loop_append (x y : Pattern 2 B) (s : Fin (n+1) → Pattern 2 B)
    (t : Fin (n+1) → Pattern 2 B) :
    loop (m := n+2+(n+1)) (Fin.append (m := n+2) (n := n+2) (Fin.cons x s : Fin (n+2) → Pattern 2 B)
        (Fin.cons y t : Fin (n+2) → Pattern 2 B)) =
      arc x y s * arc y x t := by
  rw [loop_path, path_append]
  have hf (u v : Fin (n+2) → Pattern 2 B) :
      Fin.append (m := n+2) (n := n+2) u v 0 = u 0 := Fin.append_left u v 0
  have hl (u v : Fin (n+2) → Pattern 2 B) :
      Fin.append (m := n+2) (n := n+2) u v (Fin.last (n+2+(n+1))) = v (Fin.last (n+1)) :=
    Fin.append_right u v (Fin.last (n+1))
  rw [hl, hf, path_cons, path_cons, Fin.cons_zero, Fin.cons_zero,
    ← Fin.succ_last, Fin.cons_succ, Fin.cons_succ]
  unfold arc
  ring

def pin (i : Fin m) (x : Pattern 2 B) (s : Fin m → Pattern 2 B) (j : Fin m) : Pattern 2 B :=
  if j = i then x else s j

theorem continuous_pin (i : Fin m) (x : Pattern 2 B) : Continuous (pin i x) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · simp only [pin, ite_eq_left hj]
    exact continuous_const
  · simp only [pin, ite_eq_right hj]
    exact continuous_apply _

theorem pin_cons (x z : Pattern 2 B) (s : Fin m → Pattern 2 B) :
    pin 0 x (Fin.cons z s : Fin (m+1) → Pattern 2 B) = Fin.cons x s := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [pin]
  · simp [pin]

theorem loop_one (m : ℕ) (x : Pattern 2 B) :
    (∫ s, loop (pin 0 x s) ∂Measure.pi fun _ : Fin (m+2) => prior ↥B 2) = arcZ m x x := by
  rw [integral_cons (n := m+1) _ (F := fun s => loop (pin 0 x s))
    (continuous_loop.comp (continuous_pin _ _))]
  have he (y : Pattern 2 B) (s : Fin (m+1) → Pattern 2 B) :
      loop (pin 0 x (Fin.cons y s)) = arc x x s := by
    rw [pin_cons, loop_path, path_cons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    rfl
  simp only [he, integral_const, probReal_univ, one_smul]
  rfl

theorem loop_pin (i : Fin (m+2)) (x : Pattern 2 B) :
    (∫ s, loop (pin i x s) ∂Measure.pi fun _ : Fin (m+2) => prior ↥B 2) = arcZ m x x := by
  let e := Equiv.addRight i
  have hp := measurePreserving_piCongrLeft (fun _ : Fin (m+2) => prior ↥B 2) e.symm
  rw [← loop_one m, ← hp.integral_comp' (fun s => loop (pin 0 x s))]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have he : MeasurableEquiv.piCongrLeft (fun _ => Pattern 2 B) e.symm s = s ∘ e := by
    funext j
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Pattern 2 B)
      e.symm s (e j))
  dsimp only
  rw [he]
  have h (j) : pin 0 x (s ∘ e) j = pin i x s (e j) := by
    simp [pin, e]
  refine (Fintype.prod_equiv e (fun j => realLink B (pin 0 x (s ∘ e) j,
    pin 0 x (s ∘ e) (j+1))) _ fun j => ?_).symm
  rw [h, h, show e (j + 1) = e j + 1 from add_right_comm j 1 i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle
end
