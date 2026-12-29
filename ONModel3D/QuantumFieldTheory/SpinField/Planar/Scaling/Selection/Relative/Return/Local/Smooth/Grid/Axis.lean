module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Floor

/-! Coordinate paths stay inside the endpoint box. Their exact finite
telescopes bound the change by the total coordinate length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Finset Metric

variable {I E : Type} [DecidableEq I] [NormedAddCommGroup E]

def Between (x y z : I → ℤ) : Prop :=
  ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)

private theorem update_axis (z : I → ℤ) (i : I) (u : ℤ) :
    Function.update z i u+axis i = Function.update z i (u+1) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [axis]
  · simp [Function.update_of_ne hj,axis,Pi.single_eq_of_ne hj]

private theorem norm_update_le_of_le (F : (I → ℤ) → E) (z : I → ℤ) (i : I)
    {u v : ℤ} (huv : u ≤ v) {C : ℝ}
    (h : ∀ a, u ≤ a → a < v → ‖fwdDiff (axis i) F (Function.update z i a)‖ ≤ C) :
    ‖F (Function.update z i v)-F (Function.update z i u)‖ ≤ C*‖v-u‖ := by
  let n := (v-u).toNat
  have hn : (n:ℤ) = v-u := Int.toNat_of_nonneg (sub_nonneg.mpr huv)
  have he : F (Function.update z i v)-F (Function.update z i u) =
      ∑ j ∈ range n, fwdDiff (axis i) F (Function.update z i (u+j)) := calc
    _ = F (Function.update z i (u+n))-F (Function.update z i (u+(0:ℕ))) := by
      rw [hn,show u+(v-u)=v by omega]
      simp only [Int.natCast_zero,add_zero]
    _ = _ := by
      rw [← sum_range_sub (fun j : ℕ => F (Function.update z i (u+j))) n]
      refine sum_congr rfl fun j _ => ?_
      rw [fwdDiff,update_axis,Int.natCast_succ,add_assoc]
  rw [he,← hn,Int.norm_natCast]
  have hnonneg (j : ℕ) : u ≤ u+(j:ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun (j : ℕ) hj => h (u+(j:ℤ)) (hnonneg j) ?_)).trans_eq ?_)
  · have hlt : (j:ℤ) < (n:ℤ) := by exact_mod_cast (mem_range.mp hj)
    omega
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem norm_update_sub_le (F : (I → ℤ) → E) (z : I → ℤ) (i : I)
    (u v : ℤ) {C : ℝ}
    (h : ∀ a, min u v ≤ a → a < max u v → ‖fwdDiff (axis i) F (Function.update z i a)‖ ≤ C) :
    ‖F (Function.update z i v)-F (Function.update z i u)‖ ≤ C*‖v-u‖ := by
  rcases le_total u v with huv | hvu
  · exact norm_update_le_of_le F z i huv (by simpa only [min_eq_left huv,max_eq_right huv] using h)
  · rw [norm_sub_rev,norm_sub_rev v u]
    exact norm_update_le_of_le F z i hvu (by simpa only [min_eq_right hvu,max_eq_left hvu] using h)

variable [Fintype I]

theorem norm_sub_le_of_axis (F : (I → ℤ) → E) (x y : I → ℤ) {C : ℝ}
    (h : ∀ i z, Between x y z → Between x y (z+axis i) → ‖fwdDiff (axis i) F z‖ ≤ C) :
    ‖F y-F x‖ ≤ C*(∑ i, ‖y i-x i‖) := by
  let w (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have hw (s : Finset I) : ‖F (w s)-F x‖ ≤ C*(∑ i ∈ s, ‖y i-x i‖) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      let p := w s
      have hp : p i = x i := by simp [p,w,hi]
      have hprev : Function.update p i (x i) = p := by
        rw [← hp,Function.update_eq_self]
      have hnext : Function.update p i (y i) = w (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [w]
        · simp [p,w,mem_insert,hj]
      have hbox (a : ℤ) (ha : min (x i) (y i) ≤ a) (ha' : a ≤ max (x i) (y i)) :
          Between x y (Function.update p i a) := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using And.intro ha ha'
        · rw [Function.update_of_ne hj]
          by_cases hs : j ∈ s
          · simp only [p,w,ite_eq_left hs]
            exact ⟨min_le_right _ _,le_max_right _ _⟩
          · simp only [p,w,ite_eq_right hs]
            exact ⟨min_le_left _ _,le_max_left _ _⟩
      have hone := norm_update_sub_le F p i (x i) (y i) (C := C) (fun a ha ha' => by
        apply h i _ (hbox a ha ha'.le)
        rw [update_axis]
        exact hbox (a+1) (by omega) (by omega))
      rw [hprev,hnext] at hone
      rw [sum_insert hi]
      calc
        _ ≤ ‖F (w (insert i s))-F p‖+‖F p-F x‖ := by
          simpa only [dist_eq_norm] using dist_triangle (F (w (insert i s))) (F p) (F x)
        _ ≤ C*‖y i-x i‖+C*(∑ i ∈ s, ‖y i-x i‖) := add_le_add hone ih
        _ = _ := by rw [mul_add]
  simpa only [w,mem_univ,ite_true] using hw univ

theorem norm_sub_le_of_axis_norm (F : (I → ℤ) → E) (x y : I → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i z, Between x y z → Between x y (z+axis i) → ‖fwdDiff (axis i) F z‖ ≤ C) :
    ‖F y-F x‖ ≤ C*(Fintype.card I:ℝ)*‖y-x‖ := by
  refine (norm_sub_le_of_axis F x y h).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (sum_le_sum (fun i (_ : i ∈ univ) => norm_le_pi_norm (y-x) i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

omit [DecidableEq I] in
theorem point_mem_closedBall {b k : ℕ}
    {x y z : I → ℤ} (h : Between x y z) {c : I → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hx : point b k x ∈ closedBall c R) (hy : point b k y ∈ closedBall c R) :
    point b k z ∈ closedBall c R := by
  rw [mem_closedBall,dist_eq_norm] at hx hy ⊢
  rw [pi_norm_le_iff_of_nonneg hR] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hxi hyi ⊢
  have hb' : 0 ≤ (b:ℝ)^k := pow_nonneg (Nat.cast_nonneg _) _
  have hmono {u v : ℤ} (huv : u ≤ v) :
      (u:ℝ)/(b:ℝ)^k ≤ (v:ℝ)/(b:ℝ)^k :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr huv) hb'
  have hi := h i
  rcases le_total (x i) (y i) with hxy | hyx
  · rw [min_eq_left hxy,max_eq_right hxy] at hi
    exact ⟨hxi.1.trans (sub_le_sub_right (hmono hi.1) _),
      (sub_le_sub_right (hmono hi.2) _).trans hyi.2⟩
  · rw [min_eq_right hyx,max_eq_left hyx] at hi
    exact ⟨hyi.1.trans (sub_le_sub_right (hmono hi.1) _),
      (sub_le_sub_right (hmono hi.2) _).trans hxi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
