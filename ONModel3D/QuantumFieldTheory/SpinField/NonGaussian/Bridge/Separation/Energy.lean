module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Form

/-! Pass from the finite shifted variance to the normalized form at a
remote sink. Only the columns at fixed sites need to converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter
open scoped Topology

def relative (G : Site → ℝ) (K : Site → Site → ℝ) (x y : Site) : ℝ := K x y / G y

def energy (k : Site → Site → ℝ) (r : Site → ℝ) (x y : Site) : ℝ :=
  r 0 - k 0 x * r x - k 0 y * r y +
    order (k 0 x * k x y * r y) (k 0 y * k y x * r x)

variable {G : Site → ℝ} {K k : Site → Site → ℝ} {r : Site → ℝ}

theorem energy_symm (k : Site → Site → ℝ) (r : Site → ℝ) (x y : Site) :
    energy k r x y = energy k r y x := by
  unfold energy order
  rw [sub_right_comm,add_comm (Real.sqrt _)]

theorem order_mono {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    order a b ≤ order c d :=
  pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)) 2

theorem order_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : order a b ≤ 2*(a+b) := by
  unfold order
  nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b),Real.sq_sqrt ha,Real.sq_sqrt hb]

private theorem order_div {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    order (a/d) (b/d) = order a b / d := by
  rw [order,order,Real.sqrt_div ha,Real.sqrt_div hb,← add_div,div_pow,Real.sq_sqrt hd.le]

private theorem scaled (hg : ∀ x, 0 < G x) (hk : ∀ x y, 0 ≤ K x y) (b x y : Site) :
    energy (relative G K) (fun z => relative G K z b) x y =
      form G K 0 b x y / (G x * G y * G b) := by
  unfold energy relative form
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_mul_div_comm,div_mul_div_comm,mul_comm (G y) (G x),
    order_div (mul_nonneg (mul_nonneg (hk _ _) (hk _ _)) (hk _ _))
      (mul_nonneg (mul_nonneg (hk _ _) (hk _ _)) (hk _ _))
      (mul_pos (mul_pos (hg _) (hg _)) (hg _))]
  have h₁ := hg x
  have h₂ := hg y
  have h₃ := hg b
  field_simp

theorem positive_column (hg : ∀ x, 0 < G x) (hk : ∀ x y, 0 ≤ K x y)
    (b : Site) (hs : Sharp G K 0 b) :
    Positive (energy (relative G K) (fun z => relative G K z b)) := by
  rintro u ⟨s,w,hw,hu⟩
  have h := hs s (fun x => w x / G x) (fun x hx => div_nonneg (hw x hx) (hg x).le)
  refine (div_nonneg h (hg b).le).trans_eq ?_
  unfold pair
  simp only [hu,Finset.sum_div,Finset.mul_sum,scaled hg hk]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem positive_limit {ι : Type} {p : Filter ι} [p.NeBot] {R : ι → Site → ℝ}
    (h : ∀ b, Positive (energy k (R b))) (ht : ∀ z, Tendsto (fun b => R b z) p (𝓝 (r z))) :
    Positive (energy k r) := by
  have he (x y : Site) : Tendsto (fun b => energy k (R b) x y) p (𝓝 (energy k r x y)) :=
    (((ht 0).sub ((ht x).const_mul _)).sub ((ht y).const_mul _)).add
      ((((ht y).const_mul _).sqrt.add ((ht x).const_mul _).sqrt).pow 2)
  intro u hu
  have hf := fun b => h b u hu
  obtain ⟨s,w,_,hs⟩ := hu
  simp only [pair,hs] at hf ⊢
  exact ge_of_tendsto (tendsto_finsetSum s fun x _ =>
    (tendsto_finsetSum s fun y _ => (he x y).const_mul (w y)).const_mul (w x))
    (Eventually.of_forall hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
