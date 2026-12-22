module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Hit

/-! The same trail may be tested against any real function of the ordered
list of visited vertices. Positivity follows before the unused bonds are
integrated out. This allows tests that depend on the residual list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

variable {I : Type} [DecidableEq I]

theorem depart_const_mul (a : I) (l : List (I × I)) (c : ℝ)
    (f : I → List (I × I) → ℝ) :
    depart a l (fun x w => c * f x w) = c * depart a l f := by
  induction l generalizing f with
  | nil => simp [depart]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    simp only [depart]
    rw [ih (fun x w => f x ((u,v)::w))]
    ring

variable (l : List (I × I)) (a b : I)

theorem draw_add (F G : List I → List (I × I) → ℝ) :
    draw l a b (fun t s => F t s + G t s) = draw l a b F + draw l a b G := by
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction
      generalizing a F G with
  | h l ih =>
    apply mul_left_cancel₀ (slots_pos l a b).ne'
    rw [mul_add,draw_step,draw_step,draw_step,mul_add]
    have hd := depart_plus a l (fun x w => draw w x b (fun t s => F (a::t) s))
      (fun x w => draw w x b (fun t s => G (a::t) s))
    have hc := depart_congr (f := fun x w => draw w x b (fun t s => F (a::t) s + G (a::t) s))
      (g := fun x w => draw w x b (fun t s => F (a::t) s) + draw w x b (fun t s => G (a::t) s))
      a l (fun x w hw => ih w hw x _ _)
    rw [hc,hd]
    ring

theorem draw_const_mul (c : ℝ) (F : List I → List (I × I) → ℝ) :
    draw l a b (fun t s => c * F t s) = c * draw l a b F := by
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction
      generalizing a F with
  | h l ih =>
    apply mul_left_cancel₀ (slots_pos l a b).ne'
    rw [mul_left_comm _ c,draw_step,draw_step,mul_add,mul_left_comm _ c (F [a] l),
      ← depart_const_mul]
    congr 1
    exact depart_congr a l fun x w hw => ih w hw x _

theorem draw_mono {F G : List I → List (I × I) → ℝ} (h : ∀ t s, F t s ≤ G t s) :
    draw l a b F ≤ draw l a b G := by
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction
      generalizing a F G with
  | h l ih =>
    apply le_of_mul_le_mul_left _ (slots_pos l a b)
    rw [draw_step,draw_step]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg zero_le_two (leg_nonneg a b)))
      (depart_mono a l fun x w hw => ih w hw x (fun t s => h (a::t) s))

theorem draw_zero : draw l a b (fun _ _ => 0) = 0 := by
  simpa only [zero_mul] using draw_const_mul l a b 0 (fun _ _ => 0)

theorem draw_nonneg {F : List I → List (I × I) → ℝ} (h : ∀ t s, 0 ≤ F t s) :
    0 ≤ draw l a b F :=
  (draw_zero l a b).symm.le.trans (draw_mono l a b h)

variable [Fintype I]

theorem trail_add (f g : List I → ℝ) :
    trail l a b (fun t => f t + g t) = trail l a b f + trail l a b g := by
  simp only [trail,mul_add]
  exact draw_add l a b _ _

theorem trail_const_mul (c : ℝ) (f : List I → ℝ) :
    trail l a b (fun t => c * f t) = c * trail l a b f := by
  simp only [trail,mul_left_comm _ c]
  exact draw_const_mul l a b _ _

def trail_linear : (List I → ℝ) →ₗ[ℝ] ℝ where
  toFun := trail l a b
  map_add' := trail_add l a b
  map_smul' := trail_const_mul l a b

theorem trail_zero : trail l a b (fun _ => 0) = 0 := by
  simp only [trail,mul_zero,draw_zero]

theorem trail_sub (f g : List I → ℝ) :
    trail l a b (fun t => f t - g t) = trail l a b f - trail l a b g := by
  exact map_sub (trail_linear l a b) f g

theorem trail_mono {f g : List I → ℝ} (h : ∀ t, f t ≤ g t) :
    trail l a b f ≤ trail l a b g :=
  draw_mono l a b fun t s => mul_le_mul_of_nonneg_left (h t) (orient_nonneg s 1)

theorem trail_nonneg {f : List I → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ trail l a b f :=
  (trail_zero l a b).symm.le.trans (trail_mono l a b hf)

theorem trail_sum {J : Type*} (s : Finset J) (F : J → List I → ℝ) :
    trail l a b (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, trail l a b (F i) := by
  have he : (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, F i := by
    funext t
    rw [Finset.sum_apply]
  rw [he]
  exact map_sum (trail_linear l a b) F s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
