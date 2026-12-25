module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Submatrix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Slab

/-! The low cumulants before the first report on short intervals, for a density of nearly full
mass, slow/junction.md (1) at the start. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

open scoped Classical in
/-- On an interval the low cumulants of a density are bounded by those of the state and the
change. -/
theorem short_le {R : ℕ} {s w : ℝ} (hs : s ≤ 1) (E : (SpinConfiguration N → ℝ) → ℝ) {e : ℕ}
    (a : Fin e) (t : ℤ) (u : ℝ) :
    Schatten.norm 4 (unfold a fun x : Fin e → ↥(slab s w R) =>
      if ∀ b, x b ∈ band (slab s w R) t u R then
        Tensor.joint E (scaled i j ν R (slab s w R)) x else 0) ≤
      Schatten.norm 4 (unfold a (Tensor.restrict a (band (slab 1 w R) t u R)
        fun x => |zero i j ν R (slab 1 w R) x|)) +
      Tensor.square (Tensor.restrict a (band (slab 1 w R) t u R) fun x =>
        Tensor.joint E (scaled i j ν R (slab 1 w R)) x - zero i j ν R (slab 1 w R) x) := by
  have hS : slab s w R ⊆ slab 1 w R := slab_mono hs le_rfl
  let ι : ↥(slab s w R) → ↥(slab 1 w R) := fun x => ⟨x.val,hS x.property⟩
  have hι : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z => z.val) h)
  have hι' : Function.Injective (fun (y : {k // k ≠ a} → ↥(slab s w R)) k => ι (y k)) :=
    fun y z h => funext fun k => hι (congrFun h k)
  let Z : Matrix ↥(slab 1 w R) ({k // k ≠ a} → ↥(slab 1 w R)) ℝ := unfold a (Tensor.restrict a
    (band (slab 1 w R) t u R) fun x => |zero i j ν R (slab 1 w R) x|)
  let D : Matrix ↥(slab 1 w R) ({k // k ≠ a} → ↥(slab 1 w R)) ℝ := unfold a (Tensor.restrict a
    (band (slab 1 w R) t u R) fun x =>
      |Tensor.joint E (scaled i j ν R (slab 1 w R)) x - zero i j ν R (slab 1 w R) x|)
  have h₁ : Schatten.norm 4 (unfold a fun x : Fin e → ↥(slab s w R) =>
      if ∀ b, x b ∈ band (slab s w R) t u R then
        Tensor.joint E (scaled i j ν R (slab s w R)) x else 0) ≤
      Schatten.norm 4 ((Z + D).submatrix ι fun (y : {k // k ≠ a} → ↥(slab s w R)) k => ι (y k)) := by
    refine Schatten.norm_four_le_of_abs fun v y => ?_
    let x : Fin e → ↥(slab s w R) := fun k => if h : k = a then v else y ⟨k,h⟩
    have hx : (fun k => ι (x k)) = fun k => if h : k = a then ι v else ι (y ⟨k,h⟩) := funext fun k => by
      by_cases h : k = a <;> simp [x,h]
    have hj : Tensor.joint E (scaled i j ν R (slab s w R)) x =
        Tensor.joint E (scaled i j ν R (slab 1 w R)) fun k => ι (x k) := rfl
    have hZD : (Z + D) (ι v) (fun k => ι (y k)) = if ι (x a) ∈ band (slab 1 w R) t u R then
        |zero i j ν R (slab 1 w R) fun k => ι (x k)| + |Tensor.joint E (scaled i j ν R (slab 1 w R))
          (fun k => ι (x k)) - zero i j ν R (slab 1 w R) fun k => ι (x k)| else 0 := by
      have h₂ (T : (Fin e → ↥(slab 1 w R)) → ℝ) : unfold a (Tensor.restrict a
          (band (slab 1 w R) t u R) T) (ι v) (fun k => ι (y k)) =
            if ι (x a) ∈ band (slab 1 w R) t u R then T fun k => ι (x k) else 0 := by
        rw [unfold,Matrix.of_apply,Tensor.slot,Tensor.restrict,← hx]
        congr!
        simp [x]
      have hZ : Z (ι v) (fun k => ι (y k)) = _ := h₂ _
      have hD : D (ι v) (fun k => ι (y k)) = _ := h₂ _
      rw [Matrix.add_apply,hZ,hD]
      split_ifs
      · rfl
      · exact add_zero 0
    change |if ∀ b, x b ∈ band (slab s w R) t u R then
      Tensor.joint E (scaled i j ν R (slab s w R)) x else 0| ≤ (Z + D) (ι v) (fun k => ι (y k))
    rw [hZD]
    by_cases h : ∀ b, x b ∈ band (slab s w R) t u R
    · have h₃ : ι (x a) ∈ band (slab 1 w R) t u R := h a
      rw [ite_eq_left h,ite_eq_left h₃,hj]
      have h₄ := abs_add_le (zero i j ν R (slab 1 w R) fun k => ι (x k))
        (Tensor.joint E (scaled i j ν R (slab 1 w R)) (fun k => ι (x k)) -
          zero i j ν R (slab 1 w R) fun k => ι (x k))
      rwa [add_sub_cancel] at h₄
    · rw [ite_eq_right h,abs_zero]
      split_ifs <;> positivity
  refine h₁.trans ((Schatten.norm_part_le (by norm_num) _ hι hι').trans
    ((Schatten.norm_add_le (by norm_num) Z D).trans (add_le_add le_rfl ?_)))
  refine (Schatten.norm_four_le_two D).trans ((Schatten.norm_two_unfold a _).trans_le (le_of_eq ?_))
  rw [Tensor.square,Tensor.square]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Tensor.restrict,Tensor.restrict]
  split_ifs
  · rw [sq_abs]
  · rfl

/-- The width of the intervals of an order. -/
theorem width_le {A c : ℝ} (hc : 0 < c) (hA : 4 + 402/c ≤ A) {r : ℕ} (hr : 10 ≤ r) :
    10 * (r:ℝ) ^ (2-A) ≤ 1 ∧ (10 * (r:ℝ) ^ (2-A)) ^ c ≤ (r:ℝ) ^ (-201 : ℝ) := by
  have hr' : (10:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hd : 0 < 402/c := by positivity
  have h₁ : 10 * (r:ℝ) ^ (2-A) ≤ (r:ℝ) ^ (-(402/c)/2) := by
    have h₂ : (10:ℝ) ≤ (r:ℝ) ^ (1 + 402/c/2) := by
      refine hr'.trans ?_
      conv_lhs => rw [← Real.rpow_one (r:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h₃ : (r:ℝ) ^ (2-A) ≤ (r:ℝ) ^ (-(2 + 402/c)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h₄ : (r:ℝ) ^ (1 + 402/c/2) * (r:ℝ) ^ (-(2 + 402/c)) ≤ (r:ℝ) ^ (-(402/c)/2) := by
      rw [← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans h₄
  refine ⟨h₁.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)),?_⟩
  refine (Real.rpow_le_rpow (by positivity) h₁ hc.le).trans_eq ?_
  rw [← Real.rpow_mul hr0.le]
  congr 1
  field_simp
  norm_num

/-- The intervals of the orders up to the last one are not shorter than a step of the lattice. -/
theorem width_ge {A : ℝ} (hA : 4 ≤ A) {r R : ℕ} (hr : (2:ℝ) ^ (A+1) ≤ r) (hR : 0 < R)
    (hrJ : r ≤ lastOrder A R) : 1/(R:ℝ) ≤ 10 * (r:ℝ) ^ (2-A) := by
  have h₂ : (4:ℝ) ≤ r := by
    have h₃ : (2:ℝ) ^ (2:ℝ) ≤ 2 ^ (A+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at h₃
    linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h₁ : (r:ℝ) - 1 ≤ (R:ℝ) ^ (1/(A+1)) := by
    have h₃ : ((lastOrder A R : ℕ) : ℝ) < (R:ℝ) ^ (1/(A+1)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₄ : (r:ℝ) ≤ lastOrder A R := by exact_mod_cast hrJ
    linarith
  have h₃ : (r:ℝ) ≤ 2 * (R:ℝ) ^ (1/(A+1)) := by linarith
  have h₄ : (r:ℝ) ^ (A+1) ≤ 2 ^ (A+1) * R := by
    refine (Real.rpow_le_rpow hr0.le h₃ (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hR0.le,one_div,
      inv_mul_cancel₀ (by linarith),Real.rpow_one]
  have h₅ : (r:ℝ) ^ (A+1) = (r:ℝ) ^ (A-2) * (r:ℝ) ^ (3:ℝ) := by
    rw [← Real.rpow_add hr0]
    ring_nf
  have h₆ : (r:ℝ) ≤ (r:ℝ) ^ (3:ℝ) := by
    conv_lhs => rw [← Real.rpow_one (r:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h₇ : (r:ℝ) ^ (A-2) ≤ R := by
    have h₈ : 0 ≤ (r:ℝ) ^ (A-2) := by positivity
    have h₉ : (r:ℝ) ^ (A-2) * 2 ^ (A+1) ≤ R * 2 ^ (A+1) := by
      have h₁₀ := mul_le_mul_of_nonneg_left (hr.trans h₆) h₈
      linarith
    exact le_of_mul_le_mul_right h₉ (by positivity)
  have h₈ : (r:ℝ) ^ (2-A) = ((r:ℝ) ^ (A-2))⁻¹ := by
    rw [← Real.rpow_neg hr0.le]
    ring_nf
  have h₉ : 0 < (r:ℝ) ^ (A-2) := by positivity
  rw [h₈,one_div]
  have h₁₀ := inv_anti₀ h₉ h₇
  have h₁₁ : 0 < ((r:ℝ) ^ (A-2))⁻¹ := by positivity
  linarith

/-- The low cumulants of every density of nearly full mass are small before the first report. -/
theorem start_short (hs : CumulantStart i j ν) (hl : CumulantLow i j ν) :
    ∃ A₀ : ℝ, ∃ η₁ > 0, ∀ A ≥ A₀, ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ β > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R =>
        ∀ s ≤ (1:ℝ), ∀ g : SpinConfiguration N → ℝ, Measurable g → (∀ σ, 0 ≤ g σ ∧ g σ ≤ 1) →
          1 - ∫ σ, g σ ∂ν.toMeasure ≤ Real.exp (-((n:ℝ)^κ)^β) →
            ∀ r : ℕ, firstOrder κ n ≤ r → r ≤ lastOrder A R →
              LowSmall (tilted ν.toMeasure g) (scaled i j ν R (slab s ((n:ℝ)^(-a)) R)) 0 R r A := by
  obtain ⟨c₁,hc₁,η₁,hη₁,h₁⟩ := hs
  obtain ⟨c₂,hc₂,η₂,hη₂,h₂⟩ := hl
  refine ⟨4 + 402/c₁ + 402/c₂,min η₁ η₂,lt_min hη₁ hη₂,fun A hA a ha ha1 => ?_⟩
  obtain ⟨κ₀,hκ₀,h₁⟩ := h₁ a ha ha1
  refine ⟨κ₀,hκ₀,fun κ hκ hκ' β hβ η hη hη' C₀ => ?_⟩
  obtain ⟨n₁,h₁⟩ := h₁ κ hκ hκ' β hβ η hη (hη'.trans (min_le_left _ _)) C₀
  obtain ⟨C,hC,R₂,h₂⟩ := h₂ η hη (hη'.trans (min_le_right _ _)) C₀
  have hd₁ : 0 < 402/c₁ := by positivity
  have hd₂ : 0 < 402/c₂ := by positivity
  obtain ⟨n₂,hn₂⟩ := (((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * C + 10 + 2^(A+1))).exists_forall_of_atTop
  refine ⟨max 1 (max n₁ n₂),fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨R₁,h₁⟩ := h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hnκ : 2 * C + 10 + 2^(A+1) ≤ (n:ℝ)^κ := hn₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  refine ⟨max n (max R₁ R₂),fun R hR hrec s hs' g hg hg1 hg2 r hr hrJ e he t ht b => ?_⟩
  have hRn : n ≤ R := (le_max_left _ _).trans hR
  have h2A : (0:ℝ) < 2^(A+1) := by positivity
  have hr₁ : 2 * C + 10 + 2^(A+1) ≤ (r:ℝ) :=
    hnκ.trans ((Nat.le_ceil _).trans (by exact_mod_cast hr))
  have hr10 : 10 ≤ r := by
    have : (10:ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hr0 : (0:ℝ) < r := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hR0 : 0 < R := by omega
  obtain ⟨hu1,hu₁⟩ := width_le hc₁ (by linarith : 4 + 402/c₁ ≤ A) hr10
  obtain ⟨-,hu₂⟩ := width_le hc₂ (by linarith : 4 + 402/c₂ ≤ A) hr10
  have hu := width_ge (by linarith : 4 ≤ A) (by linarith) hR0 hrJ
  have hw : 1/(R:ℝ) ≤ (n:ℝ)^(-a) := by
    have h₃ : (n:ℝ)^(-1:ℝ) ≤ (n:ℝ)^(-a) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    refine le_trans ?_ h₃
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ hn0 (by exact_mod_cast hRn)
  have hw1 : (n:ℝ)^(-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
  have k₁ := (h₂ R ((le_max_right _ _).trans ((le_max_right _ _).trans hR)) hrec _ hw hw1 e he b b).2
    t _ hu hu1
  have k₂ := (h₁ R ((le_max_left _ _).trans ((le_max_right _ _).trans hR)) hrec g hg hg1 hg2 t _ hu hu1).1
    e (by omega) (by omega) b
  refine (short_le hs' (tilted ν.toMeasure g) b t _).trans ((add_le_add k₁ k₂).trans ?_)
  have hw0 : 0 ≤ (n:ℝ)^(-a) := by positivity
  have k₃ : C * (((n:ℝ)^(-a))^c₂ * (10 * (r:ℝ)^(2-A))^c₂) ≤ C * (r:ℝ)^(-201:ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hw0 hw1 hc₂.le)).trans hu₂
  have k₄ : Real.exp (-((n:ℝ)^κ)^β/8) * (10 * (r:ℝ)^(2-A))^c₁ ≤ (r:ℝ)^(-201:ℝ) := by
    refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans hu₁
    have : 0 ≤ ((n:ℝ)^κ)^β := by positivity
    linarith
  have k₅ : (r:ℝ)^(-200:ℝ) = r * (r:ℝ)^(-201:ℝ) := by
    nth_rw 2 [← Real.rpow_one (r:ℝ)]
    rw [← Real.rpow_add hr0]
    norm_num
  have k₆ : 0 ≤ (r:ℝ)^(-201:ℝ) := by positivity
  rw [k₅]
  have k₇ : 2 * C + 10 ≤ (r:ℝ) := by linarith
  have k₈ := mul_le_mul_of_nonneg_right k₇ k₆
  have k₉ : 0 ≤ C * (r:ℝ)^(-201:ℝ) := mul_nonneg (by linarith) k₆
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
