module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Double
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Sequence
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Wide

/-! Scales with a small one-step loss have a small step of the box deficit,
which compares the loss of the field limit with `2 n - log₂ X`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility susceptibility_pos pointDecayConstant
  pointDecayConstant_pos)
open Tensor (point IsNewtonian)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem point_refine (R : ℕ) (y : Site) (e : Fin 3 → Fin 2) :
    ∃ v : QuantumFieldTheory.SpinField.OrderedPhase.Newton.Space, ‖v‖ ≤ 2 / R ∧
      point R (refine (y,e)) = (2:ℝ) • point R y + v := by
  refine ⟨WithLp.toLp 2 fun k => (((e k : ℕ) : ℝ) / R),?_,?_⟩
  · rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hk (k : Fin 3) : ‖(((e k : ℕ) : ℝ) / R)‖^2 ≤ (1 / (R:ℝ))^2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      have : ((e k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (e k).isLt
      gcongr
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, div_pow]
    have : (0:ℝ) ≤ 1 / (R:ℝ)^2 := by positivity
    push_cast
    linarith [show (2:ℝ)^2 / (R:ℝ)^2 = 4 * (1 / (R:ℝ)^2) by ring]
  · ext k
    simp only [point, refine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem norm_point_bounds {R : ℕ} (hR : 0 < R) (y : Site) :
    dist y 0 / R ≤ ‖point R y‖ ∧ ‖point R y‖ ≤ 2 * (dist y 0 / R) := by
  have hR0 : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hk (k : Fin 3) : ‖(y k : ℝ) / R‖ ≤ dist y 0 / R := by
    rw [norm_div, Real.norm_of_nonneg hR0.le]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    have := dist_le_pi_dist y 0 k
    rwa [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero] at this
  constructor
  · rw [div_le_iff₀ hR0, dist_pi_le_iff (by positivity)]
    intro k
    rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero, ← div_le_iff₀ hR0,
      ← abs_of_pos hR0, ← abs_div]
    exact PiLp.norm_apply_le (point R y) k
  · rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hk k) 2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [sq_nonneg (dist y 0 / (R:ℝ))]

/-- Doubling a site halves the Newton kernel. -/
theorem halving {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hK : IsNewtonian i j ν R)
    {r δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/4) :
    ∀ᶠ n in atTop, ∀ y : Site,
      r * R n ≤ dist y 0 → dist y 0 ≤ R n → ∀ e : Fin 3 → Fin 2,
        (1/2 - δ) * (charge i j 1 ν y / axial i j ν (R n)) ≤
          charge i j 1 ν (refine (y,e)) / axial i j ν (R n) := by
  have hη : 0 < δ/8 := by positivity
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hR
  filter_upwards [hK r 6 (δ/8) hr hη, hlarge.eventually_ge_atTop (2/(δ*r^2)),
    hlarge.eventually_ge_atTop (2/r)] with n hn h1 h2 y hy1 hy2 e
  simp only [Function.comp_apply] at h1 h2
  have hR0 : (0:ℝ) < R n := lt_of_lt_of_le (by positivity) h2
  obtain ⟨b1,b2⟩ := norm_point_bounds (Nat.cast_pos.mp hR0) y
  obtain ⟨v,hv,he⟩ := point_refine (R n) y e
  set t := ‖point (R n) y‖
  have ht1 : r ≤ t := ((le_div_iff₀ hR0).mpr hy1).trans b1
  have ht0 : 0 < t := hr.trans_le ht1
  have ht2 : t ≤ 2 := b2.trans (by
    have := (div_le_one hR0).mpr hy2
    linarith)
  have hs : 2 / (R n : ℝ) ≤ r := by
    rw [div_le_iff₀ hR0]
    rwa [div_le_iff₀ hr, mul_comm] at h2
  have hz1 : ‖point (R n) (refine (y,e))‖ ≤ 2*t + 2/(R n) := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ hv)
    rw [norm_smul]
    norm_num [t]
  have hz2 : 2*t - 2/(R n) ≤ ‖point (R n) (refine (y,e))‖ := by
    rw [he]
    have h3 := norm_sub_norm_le ((2:ℝ) • point (R n) y) (-v)
    rw [sub_neg_eq_add, norm_neg, norm_smul] at h3
    norm_num at h3
    linarith
  have hzpos : 0 < ‖point (R n) (refine (y,e))‖ := by linarith
  have hy := (abs_le.mp (hn y ht1 (by linarith))).2
  have hz := (abs_le.mp (hn (refine (y,e)) (by linarith) (by linarith))).1
  have h3 : t⁻¹/2 - δ/4 ≤ ‖point (R n) (refine (y,e))‖⁻¹ := by
    refine le_trans ?_ (inv_anti₀ hzpos hz1)
    have h4 : 1/((R n:ℝ)*(2*r^2)) ≤ δ/4 := by
      rw [div_le_iff₀ (by positivity)] at h1 ⊢
      linarith
    have h5 : t⁻¹/2 - 1/((R n:ℝ)*(2*r^2)) ≤ (2*t + 2/(R n))⁻¹ := by
      have h6 : 1/((R n:ℝ)*(2*t^2)) ≤ 1/((R n:ℝ)*(2*r^2)) := by gcongr
      refine le_trans (sub_le_sub_left h6 _) ?_
      rw [← sub_nonneg]
      have : (2*t + 2/(R n:ℝ))⁻¹ - (t⁻¹/2 - 1/((R n:ℝ)*(2*t^2))) =
          1 / ((R n:ℝ)^2 * t^2 * (2*(t + 1/(R n:ℝ)))) := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  have ht3 : 1/2 ≤ t⁻¹ := by
    rw [one_div]
    exact inv_anti₀ ht0 ht2
  have h7 : (1/2 - δ) * (charge i j 1 ν y / axial i j ν (R n)) ≤ (1/2 - δ) * (t⁻¹ + δ/8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- The box sum grows by nearly a factor four at some scale of every
sequence with vanishing loss. -/
theorem box_growth (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) {m : ℕ → ℕ}
    (hm : StrictMono m)
    (hf : Tendsto (fun n => loss (fun x => (h.point x).1) (m n + 1) -
      loss (fun x => (h.point x).1) (m n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, (4-ε) * susceptibility ν (2^(m n)) ≤ susceptibility ν (2^(m n + 1)) := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  have hg := hi.positive.twoPoint_nonneg
  have hNp : (0:ℝ) < N := by exact_mod_cast N.pos
  obtain ⟨k,μ,S,hk,hl,hs,ho,hd⟩ := exists_limit hi hm
  have hmono := hm.comp hk
  have hf' := hf.comp hk.tendsto_atTop
  obtain ⟨-,c,-,hn⟩ := flat_limit hi h₀ hX hmono hf' hl hs ho hd
  obtain ⟨K,hK,hsmall⟩ := small_box hi hmono.tendsto_atTop hl hn hd
  let i : Fin N := ⟨0,N.pos⟩
  have hKern : IsNewtonian i i ν (fun n => 2^(m (k n))) := newtonian_of_flat hN h hmono hf'
  let δ := min ε 1 / 16
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδε : 16 * δ ≤ ε := by
    have := min_le_left ε 1
    simp only [δ]
    linarith
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK) (by norm_num : (1/4:ℝ) < 1)
  have hp' : K * ((4:ℝ)^p)⁻¹ ≤ δ := by
    rw [one_div, inv_pow, lt_div_iff₀ hK] at hp
    linarith
  have hr : (0:ℝ) < ((2:ℝ)^p)⁻¹ := by positivity
  have hr1 : ((2:ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h2 : Tendsto (fun n => 2^(m (k n))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hmono.tendsto_atTop
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h2
  have hC := pointDecayConstant_pos
  obtain ⟨n,⟨hpn,hn1⟩,hn2,hn3,hn4⟩ := ((hsmall p).and ((halving h2 hKern hr hr1 hδ
    (hδ1.trans (by norm_num))).and ((hlarge.eventually_ge_atTop (26*pointDecayConstant/δ)).and
      (hKern 1 1 (1/2) one_pos (by norm_num))))).exists
  refine ⟨k n,?_⟩
  simp only [Function.comp_apply] at hpn hn1 hn3
  set R := 2^(m (k n)) with hR
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hR0 : (0:ℝ) < R := by positivity
  have hax : 0 < axial i i ν R := by
    have h0 : 0 ≤ axial i i ν R := by
      rw [axial, Growth.charge_one h.stationary h.isotropic]
      exact mul_nonneg (by positivity) (hg _)
    refine h0.lt_of_ne fun he => ?_
    have h1 : ‖point R (axis R)‖ = 1 := by
      rw [hR, norm_point, latticePoint_axis]
      simp [Pi.single_apply]
    have := hn4 (axis R) h1.ge h1.le
    rw [← he, div_zero, h1] at this
    norm_num at this
  have hsite : ∀ y ∈ box (R-1) \ box (2^(m (k n) - p)), ∀ e,
      (1/2-δ) * spinTwoPoint ν y ≤ spinTwoPoint ν (refine (y,e)) := by
    intro y hy e
    obtain ⟨hy1,hy2⟩ := Finset.mem_sdiff.mp hy
    have hd1 := QuantumFieldTheory.SpinField.Critical.box_dist_le hy1
    have hd2 : ((2:ℝ)^p)⁻¹ * R ≤ dist y 0 := by
      by_contra hlt
      refine hy2 (Fintype.mem_piFinset.mpr fun s => Finset.mem_Icc.mpr (abs_le.mp ?_))
      have h3 := dist_le_pi_dist y 0 s
      rw [Int.dist_eq, Pi.zero_apply, Int.cast_zero, sub_zero] at h3
      have h4 : ((2^(m (k n) - p) : ℕ) : ℝ) = ((2:ℝ)^p)⁻¹ * R := by
        rw [hR]
        push_cast
        rw [eq_inv_mul_iff_mul_eq₀ (by positivity), ← pow_add, Nat.add_sub_cancel' hpn]
      have h5 : |(y s : ℝ)| ≤ ((2^(m (k n) - p) : ℕ) : ℝ) := by
        rw [h4]
        exact h3.trans (not_le.mp hlt).le
      exact_mod_cast h5
    have hd3 : dist y 0 ≤ R := hd1.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
    have h3 := hn2 y hd2 hd3 e
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hax, Growth.charge_one h.stationary h.isotropic,
      Growth.charge_one h.stationary h.isotropic, mul_left_comm] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hXp := susceptibility_pos hg R
  have hA : 2^(m (k n) - p) ≤ R - 1 ∨ R - 1 < 2^(m (k n) - p) := le_or_gt _ _
  have hlay := layer_le hi (R := R) hR1
  have hlay' : 26 * pointDecayConstant * susceptibility ν R / R ≤ δ * susceptibility ν R := by
    rw [div_le_iff₀ hR0]
    rw [div_le_iff₀ hδ] at hn3
    nlinarith
  have hn1' := hn1.trans (mul_le_mul_of_nonneg_right hp' hXp.le)
  rw [pow_succ', ← hR]
  have hκ : 0 < 1/2 - δ := by linarith
  rcases hA with hA | hA
  · have h3 := susceptibility_double hg hR1 hA hsite
    have h4 : (1 - 2*δ) * susceptibility ν R ≤
        susceptibility ν (R-1) - susceptibility ν (2^(m (k n) - p)) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 8 * (1/2-δ))
    have h6 := mul_le_mul_of_nonneg_right hδε hXp.le
    have h7 : 0 ≤ δ^2 * susceptibility ν R := by positivity
    linarith
  · have h3 := QuantumFieldTheory.SpinField.Critical.susceptibility_mono hg hA.le
    nlinarith

/-- A small loss in the units of the field limit is a small step of the box deficit. -/
theorem deficit_step (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      loss (fun x => (h.point x).1) (n+1) - loss (fun x => (h.point x).1) n < δ' →
        Product.deficit ν (n+1) - Product.deficit ν n < δ := by
  refine of_flat hN h fun m hm hf => ?_
  have hlt : (2:ℝ)^(2-δ) < 4 := by
    calc (2:ℝ)^(2-δ) < 2^(2:ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 4 := by norm_num
  obtain ⟨n,hn⟩ := box_growth hN h hm hf (ε := (4 - 2^(2-δ))/2) (by linarith)
  refine ⟨n,?_⟩
  have hX := susceptibility_pos (fun x => (h.point x).1) (2^(m n))
  have hX' := susceptibility_pos (fun x => (h.point x).1) (2^(m n + 1))
  have hp : (0:ℝ) < 2^(2-δ) := Real.rpow_pos_of_pos two_pos _
  have h1 : (2:ℝ)^(2-δ) * susceptibility ν (2^(m n)) < susceptibility ν (2^(m n + 1)) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hX) hn
  have h2 := Real.logb_lt_logb one_lt_two (mul_pos hp hX) h1
  rw [Real.logb_mul hp.ne' hX.ne', Real.logb_rpow two_pos (by norm_num)] at h2
  unfold Product.deficit QuantumFieldTheory.SpinField.NonGaussian.Budget.dyadicLog
  push_cast
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
