module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Order

/-! The frozen matrix before the first report, positive/controller.md (1): its root norm is at
most the sum over the orders of the root norms of the tables, with the factorials and the powers
of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint

open Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {K m J r : ℕ} {site : Fin K → V}

omit [Fintype V] in
theorem sum_mass_le (x : Fin r → V) : ∑ e : Fin (K+1), mass site m x e ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun e => mass site m x e) (K+1),range_eq_Ico,sum_mass x K.zero_le]
  exact Finset.prod_le_one₀ (fun a _ => life_nonneg (x a) 0) fun a _ => life_le_one (x a) 0

/-- The weight of an endpoint, with the shape weight relative to a larger weight. -/
def share (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (h : ℝ) (x : Fin r → V)
    (e : ℕ) : ℝ := Real.sqrt (mass site m x e) * (Real.sqrt (Shape.weight A L T (H ∘ x)) / h)

omit [Fintype V] in
theorem sum_share_le {A : ℝ} {L T : ℕ} {H : V → ℕ} {h : ℝ} (h0 : 0 < h) (x : Fin r → V)
    (hw : Shape.weight A L T (H ∘ x) ≤ h ^ 2) :
    ∑ e : Fin (K+1), share site m A L T H h x e ^ 2 ≤ 1 := by
  have h₁ (e : Fin (K+1)) : share site m A L T H h x e ^ 2 =
      mass site m x e * (Shape.weight A L T (H ∘ x) / h ^ 2) := by
    rw [share,mul_pow,div_pow,Real.sq_sqrt (mass_nonneg _ _),Real.sq_sqrt Shape.weight_pos.le]
  simp only [h₁]
  rw [← sum_mul]
  have h₂ : Shape.weight A L T (H ∘ x) / h ^ 2 ≤ 1 := (div_le_one (pow_pos h0 2)).mpr hw
  have h₃ : 0 ≤ Shape.weight A L T (H ∘ x) / h ^ 2 :=
    div_nonneg Shape.weight_pos.le (sq_nonneg _)
  exact (mul_le_of_le_one_left h₃ (sum_mass_le x)).trans h₂

omit [Fintype V] in
theorem coef_share {A : ℝ} {L T : ℕ} {H : V → ℕ} {v h : ℝ} (hv : 0 < v) (h0 : 0 < h)
    (r : Fin (J+1)) (x : Fin r → V) (e : Fin (K+1)) :
    coef site m A L T H v (⟨r,(x,e)⟩ : Cell J K V) =
      Real.sqrt (1 / (r.val.factorial * v^(2*r.val))) * (share site m A L T H h x e * h) := by
  have hf : (0:ℝ) < 1 / (r.val.factorial * v^(2*r.val)) := by positivity
  have h₁ : square A L T H v x * mass site m x e = 1 / (r.val.factorial * v^(2*r.val)) *
      (mass site m x e * Shape.weight A L T (H ∘ x)) := by
    rw [square]
    ring
  rw [coef]
  simp only
  rw [h₁,Real.sqrt_mul hf.le,Real.sqrt_mul (mass_nonneg _ _),share]
  have h₂ := h0.ne'
  field_simp

open scoped Classical in
theorem initial_norm {A : ℝ} {L T : ℕ} (H : V → ℕ) {v : ℝ} (hv : 0 < v) (I : Option (Set V))
    {Γ : (r : ℕ) → (Fin r → V) → (r' : ℕ) → (Fin r' → V) → ℝ}
    (hpos : (markedMatrix I I (pairMatrix (J := J) site m A L T H v fun _ => Γ)).PosSemidef)
    {h : (r : ℕ) → (Fin r → V) → ℝ} (h0 : ∀ r x, 0 < h r x)
    (hw : ∀ r x, Shape.weight A L T (H ∘ x) ≤ h r x ^ 2) {b : ℕ → ℝ}
    (hN : ∀ r ≤ J, Schatten.norm 4 (Matrix.of fun x y : {x : Fin r → V // Marked I x} =>
      h r x.val * h r y.val * Γ r x.val r y.val) ^ (1/2 : ℝ) ≤ b r) :
    Schatten.norm 4 (markedMatrix I I (pairMatrix (J := J) site m A L T H v fun _ => Γ)) ^ (1/2 : ℝ) ≤
      ∑ r ∈ range (J+1), b r / (Real.sqrt r.factorial * v^r) := by
  refine (Schatten.norm_le_sum_part (by norm_num) hpos fun a : Cell J K V => a.1).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun r => b r / (Real.sqrt r.factorial * v^r))]
  refine sum_le_sum fun r _ => ?_
  let f : ℝ := 1 / (r.val.factorial * v^(2*r.val))
  have hf : 0 < f := by positivity
  let N : Matrix {x : Fin r → V // Marked I x} {x : Fin r → V // Marked I x} ℝ :=
    Matrix.of fun x y => h r x.val * h r y.val * Γ r x.val r y.val
  let c (x : {x : Fin r → V // Marked I x}) (e : Fin (K+1)) : ℝ :=
    share site m A L T H (h r x.val) x.val e
  have hc (x : {x : Fin r → V // Marked I x}) : ∑ e, c x e ^ 2 ≤ 1 :=
    sum_share_le (h0 r x.val) x.val (hw r x.val)
  have hco (x : {x : Fin r → V // Marked I x}) (e : Fin (K+1)) :
      coef site m A L T H v (⟨r,(x.val,e)⟩ : Cell J K V) = Real.sqrt f * (c x e * h r x.val) :=
    coef_share hv (h0 r x.val) r x.val e
  have h₁ := order_norm (p := 4) (by norm_num) r
    (M := markedMatrix I I (pairMatrix (J := J) site m A L T H v fun _ => Γ))
    (j := fun x : {x : Fin r → V // Marked I x} => x.val) Subtype.val_injective hc (f • N) ?_ ?_ ?_
  · have h₂ : Schatten.norm 4 (f • N) ^ (1/2 : ℝ) =
        Schatten.norm 4 N ^ (1/2 : ℝ) / (Real.sqrt r.val.factorial * v^r.val) := by
      have h₃ : Real.sqrt f = (Real.sqrt r.val.factorial * v^r.val)⁻¹ := by
        simp only [f]
        rw [one_div,Real.sqrt_inv,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm 2 r.val,pow_mul,
          Real.sqrt_sq (by positivity)]
      rw [Schatten.norm_smul (by norm_num),abs_of_pos hf,
        Real.mul_rpow hf.le (Schatten.norm_nonneg _ _),← Real.sqrt_eq_rpow f,h₃,mul_comm,
        ← div_eq_mul_inv]
    refine (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) h₁ (by norm_num)).trans ?_
    rw [h₂]
    exact div_le_div_of_nonneg_right (hN r (Nat.lt_succ_iff.mp r.isLt)) (by positivity)
  · intro x y e e'
    rw [markedMatrix,of_apply,ite_eq_left ⟨x.property,y.property⟩,pairMatrix,of_apply,hco x e,hco y e',
      Matrix.smul_apply,smul_eq_mul]
    simp only [N,of_apply]
    have h₂ := Real.mul_self_sqrt hf.le
    linear_combination (c x e * h r x.val * (c y e' * h r y.val) * Γ r x.val r y.val) * h₂
  · intro x e a ha
    rw [markedMatrix,of_apply] at ha
    exact ⟨⟨x,(ite_ne_right_iff.mp ha).1.1⟩,rfl⟩
  · intro x e a ha
    rw [markedMatrix,of_apply] at ha
    exact ⟨⟨x,(ite_ne_right_iff.mp ha).1.2⟩,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Endpoint
end
