module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word

/-! A rectangle is an ordered product of its one-step transfers.
The middle rectangle is therefore a time slab with a known reshuffled Gram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Matrix Balance.Heat.Board
open scoped Classical

variable {C : Type} [Fintype C]

def stripe (p : ℕ+) (V : C → ℝ) (B E : C → C → ℝ) (x : C × C) :
    Matrix (Wire p C) (Wire p C) ℝ :=
  fun t u => rect p 1 V B E (fun _ => x.1) (fun _ => x.2) t u

theorem rect_join_vertical (p q r : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    (x₀ y₀ : Wire q C) (x₁ y₁ : Wire r C) (t u : Wire p C) :
    rect p (q+r) V B E (Fin.append x₀ x₁) (Fin.append y₀ y₁) t u =
      ∑ w : Wire p C, rect p q V B E x₀ y₀ t w * rect p r V B E x₁ y₁ w u := by
  calc
    _ = rect (q+r) p V B E t u (Fin.append x₀ x₁) (Fin.append y₀ y₁) :=
      rect_swap p (q+r) V B E (Fin.append x₀ x₁) (Fin.append y₀ y₁) t u
    _ = ∑ w, rect q p V B E t w x₀ y₀ * rect r p V B E w u x₁ y₁ :=
      rect_join q r p V B E hE t u x₀ y₀ x₁ y₁
    _ = _ := by simp_rw [← rect_swap p q V B E,← rect_swap p r V B E]

private theorem interval_last {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → Matrix J J ℝ) (n : ℕ) (w : Fin (n+1) → I) :
    Time.interval A (n+1) w =
      Time.interval A n (fun i => w i.castSucc) * A (w (Fin.last n)) := by
  simp only [Time.interval,List.ofFn_succ_last,List.prod_append,List.prod_cons,List.prod_nil,mul_one]

omit [Fintype C] in
private theorem append_last {n : ℕ} (x : Fin (n+1) → C) :
    Fin.append (fun i => x i.castSucc) (fun _ : Fin 1 => x (Fin.last n)) = x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    congr 1
    apply Fin.ext
    have hb : b = 0 := Subsingleton.elim _ _
    simp [hb]

private theorem interval_rect_succ (p : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    (n : ℕ) (x y : Fin (n+1) → C) (t u : Wire p C) :
    Time.interval (stripe p V B E) (n+1) (fun i => (x i,y i)) t u =
      rect p ⟨n+1,Nat.succ_pos n⟩ V B E x y t u := by
  induction n generalizing t u with
  | zero =>
    change Time.interval (stripe p V B E) 1 (fun i => (x i,y i)) t u = rect p 1 V B E x y t u
    simp only [Time.interval,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,stripe]
    have hz (i : Fin (0+1)) : (0 : Fin (0+1)) = i := by
      apply Fin.ext
      have h := i.isLt
      simp only [Nat.zero_add,Fin.val_zero] at *
      omega
    exact congrArg₂ (fun a b => rect p 1 V B E a b t u)
      (funext fun i => congrArg x (hz i)) (funext fun i => congrArg y (hz i))
  | succ n ih =>
    let q : ℕ+ := ⟨n+1,Nat.succ_pos n⟩
    let x₀ : Wire q C := fun i => x i.castSucc
    let y₀ : Wire q C := fun i => y i.castSucc
    let x₁ : Wire 1 C := fun _ => x (Fin.last (n+1))
    let y₁ : Wire 1 C := fun _ => y (Fin.last (n+1))
    calc
      _ = ∑ w, rect p q V B E x₀ y₀ t w * rect p 1 V B E x₁ y₁ w u := by
        rw [interval_last,Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        change Time.interval (stripe p V B E) (n+1) (fun i => (x₀ i,y₀ i)) t w *
          rect p 1 V B E x₁ y₁ w u = _
        rw [ih x₀ y₀ t w]
      _ = rect p (q+1) V B E (Fin.append x₀ x₁) (Fin.append y₀ y₁) t u :=
        (rect_join_vertical p q 1 V B E hE x₀ y₀ x₁ y₁ t u).symm
      _ = _ := by
        have hx : Fin.append x₀ x₁ = x := append_last x
        have hy : Fin.append y₀ y₁ = y := append_last y
        exact congrArg₂ (fun a b => rect p (q+1) V B E a b t u) hx hy

theorem interval_rect (p q : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)
    (x y : Wire q C) (t u : Wire p C) :
    Time.interval (stripe p V B E) q.val (fun i => (x i,y i)) t u = rect p q V B E x y t u := by
  obtain ⟨q,hq⟩ := q
  cases q with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | succ n => exact interval_rect_succ p V B E hE n x y t u

def middleRect (k m : ℕ+) (V : C → ℝ) (B E : C → C → ℝ) :
    Matrix (Wire k C × Wire k C) (Wire m C × Wire m C) ℝ :=
  fun w z => rect k m V B E z.1 z.2 w.1 w.2

theorem middleRect_slab (k m : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b) :
    middleRect k m V B E = Time.slab (stripe m V B E) k.val := by
  ext w z
  simp only [middleRect,Time.slab,interval_rect m k V B E hE,rect_swap k m V B E]

theorem middleRect_gram (k m : ℕ+) (V : C → ℝ) (B E : C → C → ℝ)
    (hE : ∀ a b, (∑ w, E a w * E b w) = B a b) (r r' s s' : Wire m C) :
    (∑ a, ∑ b, middleRect k m V B E (a,b) (r,s) * middleRect k m V B E (a,b) (r',s')) =
      (Balance.reflected (stripe m V B E)^k.val) (r,r') (s,s') := by
  have h := Time.slab_gram (stripe m V B E) k.val r s r' s'
  rw [← middleRect_slab k m V B E hE] at h
  simpa only [Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
