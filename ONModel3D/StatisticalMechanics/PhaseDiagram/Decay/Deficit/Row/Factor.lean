module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Split

/-! The square sum of the product of two factors after a removal of rows and a
restriction to intervals of times, slow/far.md, the two kinds of finite variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (singular singular_nonneg exists_svd top)

variable {T R C J P : Type} [Fintype T] [Fintype R] [Fintype C] [Fintype J] [Fintype P]
  [DecidableEq R] [DecidableEq C]


/-- A removal applied to the first factor. -/
structure Removal (f : Matrix T R ℝ → Matrix T R ℝ) (κ : ℝ) : Prop where
  add : ∀ U U', f (U + U') = f U + f U'
  op : ∀ U B, 0 ≤ B → Op U B → Op (f U) (κ * B)
  total_le : ∀ U, total (f U) ≤ total U

/-- A restriction applied to the product of the second factor with the family `X`. -/
structure Restriction (g : Matrix T C ℝ → Matrix T P ℝ) (X : Matrix C J ℝ) (κ : ℝ) : Prop where
  add : ∀ V V', g (V + V') = g V + g V'
  op : ∀ V B, 0 ≤ B → Op V B → Op (g V) (κ * B)
  total_le : ∀ V, total (g V) ≤ total (V * X)

theorem op_top (U : Matrix T R ℝ) : Op U (top U ^ 2) := by
  obtain ⟨x,y,hx,hy,hU,-⟩ := exists_svd U
  conv => arg 1; rw [hU]
  refine op_sum hx hy (sq_nonneg _) fun i => pow_le_pow_left₀ (singular_nonneg U i) ?_ 2
  exact le_ciSup (Set.finite_range _).bddAbove i

theorem top_nonneg (U : Matrix T R ℝ) : 0 ≤ top U := Real.iSup_nonneg fun i => singular_nonneg U i

/-- A bound for all larger positive values holds for the values. -/
theorem le_of_forall_larger {t k a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u v, a ≤ u → b ≤ v → 0 < u → 0 < v → t ≤ k * (u * v)^2) : t ≤ k * (a * b)^2 := by
  have h1 : Filter.Tendsto (fun ε : ℝ => k * ((a+ε) * (b+ε))^2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (k * ((a+0) * (b+0))^2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun ε : ℝ =>
      k * ((a+ε) * (b+ε))^2).continuousAt
  rw [add_zero, add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  exact h _ _ (by linarith) (by linarith) (by linarith) (by linarith)

variable {f : Matrix T R ℝ → Matrix T R ℝ} {g : Matrix T C ℝ → Matrix T P ℝ} {X : Matrix C J ℝ}
  {Z r : ℝ}

omit [DecidableEq R] [DecidableEq C] in
theorem total_pair_le (hf : Removal f Z) (hg : Restriction g X Z) (hZ : 1 ≤ Z)
    {U : Matrix T R ℝ} {B : ℝ} (hB : 0 ≤ B) (hU : Op U B) (V : Matrix T C ℝ) :
    total ((f U)ᵀ * g V) ≤ Z * B * total (V * X) :=
  (total_mul_left ((hf.op U B hB hU).transpose (by positivity)) _).trans
    (mul_le_mul_of_nonneg_left (hg.total_le V) (by positivity))

omit [DecidableEq R] [DecidableEq C] in
theorem total_pair_le' (hf : Removal f Z) (hg : Restriction g X Z) (hZ : 1 ≤ Z)
    (U : Matrix T R ℝ) {V : Matrix T C ℝ} {B : ℝ} (hB : 0 ≤ B) (hV : Op V B) :
    total ((f U)ᵀ * g V) ≤ Z * B * total U := by
  refine (total_mul_right ((hg.op V B hB hV).transpose (by positivity)) _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [total_transpose]
  exact hf.total_le U

section Pair

variable (hf : Removal f Z) (hg : Restriction g X Z) (hZ : 1 ≤ Z) (hr : 1 ≤ r)
  (hXr : total X ≤ r) (hX : Op Xᵀ Z)

include hf hg hZ hr hXr hX

/-- The first factor in the operator norm. -/
theorem total_top_four (U : Matrix T R ℝ) (V : Matrix T C ℝ) :
    total ((f U)ᵀ * g V) ≤ 4 * Z^2 * √r * (top U * Schatten.norm 4 V)^2 := by
  have hr0 : 0 < √r := Real.sqrt_pos.mpr (by linarith)
  refine le_of_forall_larger (top_nonneg U) (Schatten.norm_nonneg _ _) fun u v hu hv hu0 hv0 => ?_
  have h1 := total_pair_le hf hg hZ (sq_nonneg u)
    ((op_top U).mono (pow_le_pow_left₀ (top_nonneg U) hu 2)) V
  have hv' : Schatten.norm ((4:ℕ):ℝ) V ≤ v := by exact_mod_cast hv
  have h2 := total_mul_cut (by norm_num) (θ := v / √√r) (by positivity) hv' (by linarith) hX
  have h3 : (v / √√r)^2 = v^2 / √r := by rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg r)]
  have h4 : v^4 / (v / √√r)^(4-2) = v^2 * √r := by
    rw [show 4-2 = 2 from rfl, h3]; field_simp
  rw [h4, h3] at h2
  have h5 : v^2 / √r * total X ≤ v^2 * √r := by
    refine (mul_le_mul_of_nonneg_left hXr (by positivity)).trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, div_eq_iff hr0.ne', mul_assoc, Real.mul_self_sqrt (by linarith)]
  have h6 : v^2 * √r ≤ Z * (v^2 * √r) := le_mul_of_one_le_left (by positivity) hZ
  calc _ ≤ Z * u^2 * total (V * X) := h1
    _ ≤ Z * u^2 * (4 * (Z * (v^2 * √r))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

omit hX in
/-- The second factor in the operator norm. -/
theorem total_four_top (U : Matrix T R ℝ) (V : Matrix T C ℝ) :
    total ((f U)ᵀ * g V) ≤ 4 * Z^2 * √r * (Schatten.norm 4 U * top V)^2 := by
  have hr0 : 0 < √r := Real.sqrt_pos.mpr (by linarith)
  refine le_of_forall_larger (Schatten.norm_nonneg _ _) (top_nonneg V) fun u v hu hv hu0 hv0 => ?_
  have hV := (op_top V).mono (pow_le_pow_left₀ (top_nonneg V) hv 2)
  have hu' : Schatten.norm ((4:ℕ):ℝ) U ≤ u := by exact_mod_cast hu
  obtain ⟨U₁,U₂,hU,h1,-,h2⟩ := cut (by norm_num) (θ := u / √√r) (by positivity) hu'
  have h3 : (u / √√r)^2 = u^2 / √r := by rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg r)]
  have h4 : u^4 / (u / √√r)^(4-2) = u^2 * √r := by
    rw [show 4-2 = 2 from rfl, h3]; field_simp
  rw [h3] at h1
  rw [h4] at h2
  rw [hU, hf.add, transpose_add, Matrix.add_mul]
  have h5 := total_pair_le hf hg hZ (by positivity) h1 V
  have h6 := total_pair_le' hf hg hZ U₂ (sq_nonneg v) hV
  have h7 : total (V * X) ≤ v^2 * r :=
    (total_mul_left hV X).trans (mul_le_mul_of_nonneg_left hXr (sq_nonneg v))
  have h8 : Z * (u^2 / √r) * total (V * X) ≤ Z * (√r * (u * v)^2) := by
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc]
    congr 1
    rw [div_mul_eq_mul_div, div_eq_iff hr0.ne']
    calc _ = u^2 * v^2 * r := by ring
      _ = u^2 * v^2 * (√r * √r) := by rw [Real.mul_self_sqrt (by linarith)]
      _ = _ := by ring
  have h9 : Z * v^2 * total U₂ ≤ Z * (√r * (u * v)^2) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))
  have h10 : Z * (√r * (u * v)^2) ≤ Z^2 * (√r * (u * v)^2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith [total_add_le ((f U₁)ᵀ * g V) ((f U₂)ᵀ * g V)]

/-- The factors of the deduction. -/
theorem total_seven_eight (U : Matrix T R ℝ) (V : Matrix T C ℝ) :
    total ((f U)ᵀ * g V) ≤ 16 * Z^2 * r^(99/200:ℝ) *
      (Schatten.norm 7 U * Schatten.norm 8 V)^2 := by
  have hr0 : 0 < r := by linarith
  refine le_of_forall_larger (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _)
    fun u v hu hv hu0 hv0 => ?_
  have hu' : Schatten.norm ((7:ℕ):ℝ) U ≤ u := by exact_mod_cast hu
  have hv' : Schatten.norm ((8:ℕ):ℝ) V ≤ v := by exact_mod_cast hv
  have hp (x : ℝ) : 0 < r^x := Real.rpow_pos_of_pos hr0 x
  have hq (x : ℝ) (n : ℕ) : (r^x)^n = r^(x*n) := by rw [Real.rpow_mul hr0.le, Real.rpow_natCast]
  have hm {x : ℝ} (hx : x ≤ 99/200) : r^x ≤ r^(99/200:ℝ) := Real.rpow_le_rpow_of_exponent_le hr hx
  obtain ⟨U₁,U₂,hU,h1,h2,h3⟩ := cut (by norm_num) (θ := u * r^(-(13/100):ℝ))
    (mul_pos hu0 (hp _)) hu'
  obtain ⟨V₁,V₂,hV,k1,-,k3⟩ := cut (by norm_num) (θ := v * r^(-(31/400):ℝ))
    (mul_pos hv0 (hp _)) hv'
  have k4 := total_mul_cut (by norm_num) (θ := v * r^(-(1/8):ℝ)) (mul_pos hv0 (hp _)) hv'
    (by linarith) hX
  have hs : (0:ℝ) < Z^2 * (u * v)^2 := by positivity
  -- the three products
  have e1 : total ((f U₁)ᵀ * g V) ≤ 4 * (Z^2 * (u * v)^2 * r^(99/200:ℝ)) := by
    have h5 := total_pair_le hf hg hZ (sq_nonneg _) h1 V
    have h6 : total (V * X) ≤ 4 * (Z * (v^2 * r^(3/4:ℝ))) := by
      have a1 : (v * r^(-(1/8):ℝ))^2 * total X ≤ v^2 * r^(3/4:ℝ) := by
        refine (mul_le_mul_of_nonneg_left hXr (sq_nonneg _)).trans (le_of_eq ?_)
        rw [mul_pow, hq, mul_assoc]
        congr 1
        nth_rw 2 [← Real.rpow_one r]
        rw [← Real.rpow_add hr0]; norm_num
      have a2 : v^8 / (v * r^(-(1/8):ℝ))^(8-2) = v^2 * r^(3/4:ℝ) := by
        rw [show 8-2 = 6 from rfl, mul_pow, hq, div_eq_iff (by positivity)]
        have : r^(3/4:ℝ) * r^(-(1/8:ℝ) * (6:ℕ)) = 1 := by
          rw [← Real.rpow_add hr0]; norm_num
        linear_combination (-v^8) * this
      rw [a2] at k4
      have a3 : v^2 * r^(3/4:ℝ) ≤ Z * (v^2 * r^(3/4:ℝ)) :=
        le_mul_of_one_le_left (by positivity) hZ
      linarith
    calc _ ≤ Z * (u * r^(-(13/100):ℝ))^2 * total (V * X) := h5
      _ ≤ Z * (u * r^(-(13/100):ℝ))^2 * (4 * (Z * (v^2 * r^(3/4:ℝ)))) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 4 * (Z^2 * (u * v)^2 * (r^(-(13/100:ℝ) * (2:ℕ)) * r^(3/4:ℝ))) := by
        rw [mul_pow u, hq]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hr0]
        have := hm (x := -(13/100:ℝ) * (2:ℕ) + 3/4) (by norm_num)
        gcongr
  have e2 : total ((f U₂)ᵀ * g V₁) ≤ Z^2 * (u * v)^2 * r^(99/200:ℝ) := by
    have h5 := total_pair_le' hf hg hZ U₂ (sq_nonneg _) k1
    have a1 : u^7 / (u * r^(-(13/100):ℝ))^(7-2) = u^2 * r^(13/20:ℝ) := by
      rw [show 7-2 = 5 from rfl, mul_pow, hq, div_eq_iff (by positivity)]
      have : r^(13/20:ℝ) * r^(-(13/100:ℝ) * (5:ℕ)) = 1 := by
        rw [← Real.rpow_add hr0]; norm_num
      linear_combination (-u^7) * this
    rw [a1] at h3
    calc _ ≤ Z * (v * r^(-(31/400):ℝ))^2 * total U₂ := h5
      _ ≤ Z * (v * r^(-(31/400):ℝ))^2 * (u^2 * r^(13/20:ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Z * (u * v)^2 * (r^(-(31/400:ℝ) * (2:ℕ)) * r^(13/20:ℝ)) := by
        rw [mul_pow v, hq]; ring
      _ ≤ _ := by
        rw [← Real.rpow_add hr0]
        have := hm (x := -(31/400:ℝ) * (2:ℕ) + 13/20) (by norm_num)
        have : Z ≤ Z^2 := by nlinarith
        gcongr
  have e3 : total ((f U₂)ᵀ * g V₂) ≤ Z^2 * (u * v)^2 * r^(99/200:ℝ) := by
    have h5 := total_pair_le hf hg hZ (sq_nonneg _) h2 V₂
    have a1 : v^8 / (v * r^(-(31/400):ℝ))^(8-2) = v^2 * r^(93/200:ℝ) := by
      rw [show 8-2 = 6 from rfl, mul_pow, hq, div_eq_iff (by positivity)]
      have : r^(93/200:ℝ) * r^(-(31/400:ℝ) * (6:ℕ)) = 1 := by
        rw [← Real.rpow_add hr0]; norm_num
      linear_combination (-v^8) * this
    rw [a1] at k3
    have h6 := (total_mul_right hX V₂).trans (mul_le_mul_of_nonneg_left k3 (by linarith))
    calc _ ≤ Z * u^2 * total (V₂ * X) := h5
      _ ≤ Z * u^2 * (Z * (v^2 * r^(93/200:ℝ))) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = Z^2 * (u * v)^2 * r^(93/200:ℝ) := by ring
      _ ≤ _ := by
        have := hm (x := 93/200) (by norm_num)
        gcongr
  have e4 : total ((f U)ᵀ * g V) ≤ 2 * total ((f U₁)ᵀ * g V) +
      2 * (2 * total ((f U₂)ᵀ * g V₁) + 2 * total ((f U₂)ᵀ * g V₂)) := by
    have h5 : (f U)ᵀ * g V = (f U₁)ᵀ * g V + (f U₂)ᵀ * g V := by
      rw [hU, hf.add, transpose_add, Matrix.add_mul]
    have h6 : (f U₂)ᵀ * g V = (f U₂)ᵀ * g V₁ + (f U₂)ᵀ * g V₂ := by
      conv_lhs => rw [hV, hg.add, Matrix.mul_add]
    rw [h5]
    refine (total_add_le _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) _)
    rw [h6]
    exact total_add_le _ _
  linarith [mul_pos hs (hp (99/200))]

end Pair

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
