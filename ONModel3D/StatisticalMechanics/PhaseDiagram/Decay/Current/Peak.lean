module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Between
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Normal
import Mathlib.Analysis.SpecificLimits.Normed

/-! The lower bound of the normal angular current at one scale in terms of the
two-point function at a scale larger by a power of the logarithm, ward/peak.md
(1), first line, with a larger power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory Filter Finset
open StatisticalMechanics.PhaseDiagram.Infrared
open QuantumFieldTheory.SpinField.Critical.Cut (crossing speed abs_difference_crossing)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem near_sum {I : Type*} {X n : ℕ} {E : ℝ} (S : Finset I) (w : I → ℝ) (f : I → ℕ → ℝ)
    (hw : ∀ e ∈ S, |w e| ≤ 1) (h : ∀ e ∈ S, Near X n E (f e)) (β : ℝ) :
    Near X n (|β| * (S.card * E)) (fun x => β * ∑ e ∈ S, w e * f e x) := by
  classical
  choose! p hp he using h
  refine ⟨Polynomial.C β * ∑ e ∈ S, Polynomial.C (w e) * p e,?_,fun x hx => ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
      fun e h => (Polynomial.natDegree_C_mul_le _ _).trans (hp e h))
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    rw [← mul_sub, abs_mul, ← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    refine (sum_le_card_nsmul _ _ E fun e h => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw e h)).trans (he e h x hx)

theorem slip_nonneg (T p X r : ℕ) : 0 ≤ slip T p X r := by unfold slip; positivity

/-- The Ward identity at the heights `8 * T * x`, solved for its value at zero. -/
theorem contact (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ T p m r : ℕ, 1 ≤ T → 1 ≤ r → 4*r < m → 1 ≤ p →
      3*T + 8*(m^2*T) ≤ 2*p → Real.exp 1 * (m^2 : ℕ) * ((4*T : ℕ)/p : ℝ) ≤ 1/2 →
      axial i j ν (4*(4*p)) ≤ (2*m+1) * (C * (4*p:ℝ)^2 * Real.sqrt (flow i j ν T) * axial i j ν T
        + C * (4*p:ℝ)^3 * slip T p (m^2) r) := by
  obtain ⟨C₁,hC₁,h₁⟩ := crossing_card
  obtain ⟨C₂,hC₂,h₂⟩ := normal hN h hij
  have hβ := h.pos
  refine ⟨2*β*C₁*(C₂+1),by positivity,fun T p m r hT hr hm hp hs hη => ?_⟩
  set D := 4*p with hD
  have hTD : T ≤ D := by omega
  obtain ⟨c₁,c₂⟩ := h₁ T D hT hTD
  let S := crossing (slab T D)
  let w (e : LatticeBond) : ℝ := difference (speed (slab T D)) e
  have hw : ∀ e ∈ S, |w e| ≤ 1 := fun e he => (abs_difference_crossing he).le
  let f (x : ℕ) : ℝ := β * ∑ e ∈ S.filter (fun e => ¬ e.2 = 0), w e * reading i j ν D e (8*T*x)
  let g (x : ℕ) : ℝ := β * ∑ e ∈ S.filter (fun e => e.2 = 0), w e * reading i j ν D e (8*T*x)
  have hfg (x : ℕ) : g x + f x = β * ∑ e ∈ S, w e * reading i j ν D e (8*T*x) := by
    simp only [f, g]
    rw [← mul_add, sum_filter_add_sum_filter_not]
  have hN' : (0:ℝ) < N := by exact_mod_cast N.pos
  have h0 : g 0 + f 0 = axial i j ν (4*D) / 2 := by
    rw [hfg, mul_zero, axial_eq h]
    have := ward_zero (T := T) h hij (D := D) (by omega)
    rw [← this]
    field_simp
  have h1 (x : ℕ) (hx : 1 ≤ x) : g x + f x = 0 := by
    rw [hfg]
    refine (ward_far h i j ?_).symm
    nlinarith
  set A := Real.sqrt (flow i j ν T) * axial i j ν T
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (axial_nonneg h i j T)
  set B := β * (C₁ * (D:ℝ)^2 * (C₂ * A))
  have hB (x : ℕ) : |g x| ≤ B := by
    simp only [g, B]
    rw [abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hβ.le
    refine (sum_le_card_nsmul _ _ (C₂*A) fun e he => ?_).trans ?_
    · obtain ⟨he,he'⟩ := mem_filter.mp he
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw e he)).trans ?_
      refine (h₂ T D (8*T*x) hT hTD ?_ e he he').trans_eq (by simp only [A]; ring)
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · exact .inl (by simp)
      · right; nlinarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right c₂ (by positivity)
  have hslip := slip_nonneg T p (m^2) r
  have hX : 1 ≤ m^2 := Nat.one_le_pow _ _ (by omega)
  have hrX : r ≤ m^2 := by nlinarith
  have hn : Near (m^2) (4*r) (β * (C₁ * (D:ℝ)^3 * slip T p (m^2) r)) f := by
    refine (near_sum _ w (fun e x => reading i j ν D e (8*T*x)) (fun e he => hw e (mem_filter.mp he).1)
      (fun e he => near_side h hij hX hr hrX hp hD hs hη (mem_filter.mp he).1
        (mem_filter.mp he).2) β).mono le_rfl ?_
    rw [abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hslip) hβ.le
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans c₁
  set E := β * (C₁ * (D:ℝ)^3 * slip T p (m^2) r)
  have hE : 0 ≤ E := by positivity
  have hf := hn.extrapolate hm (B := B) fun x hx _ => by
    rw [eq_neg_of_add_eq_zero_right (h1 (x^2) (Nat.one_le_pow _ _ hx)), abs_neg]
    exact hB _
  have ht : axial i j ν (4*D) / 2 ≤ (2*m+1)*(B+E) := by
    rw [← h0]
    have := le_abs_self (g 0)
    have := le_abs_self (f 0)
    linarith [hB 0]
  have hD' : (D:ℝ) = 4*p := by rw [hD]; push_cast; ring
  rw [← hD']
  have e1 : 2*B ≤ 2*β*C₁*(C₂+1) * (D:ℝ)^2 * Real.sqrt (flow i j ν T) * axial i j ν T := by
    have : 0 ≤ 2*β*C₁*(D:ℝ)^2*A := by positivity
    simp only [B, A] at this ⊢
    linarith
  have e2 : 2*E ≤ 2*β*C₁*(C₂+1) * (D:ℝ)^3 * slip T p (m^2) r := by
    have : 0 ≤ 2*β*C₁*C₂*(D:ℝ)^3*slip T p (m^2) r := by positivity
    simp only [E]
    linarith
  have hm' : (0:ℝ) ≤ 2*m+1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) hm']

theorem slip_small (K : ℝ) (hK : 0 ≤ K) : ∀ᶠ l : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → T < 2^(l+1) →
    K * (2*(4*l+1:ℕ)+1) * (4*(T*l^10:ℕ):ℝ)^5 * slip T (T*l^10) ((4*l+1)^2) l ≤ 1 := by
  have ht := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 51
    (show |(1/2:ℝ)| < 1 by norm_num [abs_of_pos])).const_mul (K*11*32768*8))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos, eventually_ge_atTop 100000] with l hl hl' T hT hT'
  have hl1 : (100000:ℝ) ≤ l := by exact_mod_cast hl'
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hT2 : (T:ℝ) ≤ 2^(l+1) := by exact_mod_cast hT'.le
  have hl0 : (0:ℝ) < l := by linarith
  have hX : (((4*l+1)^2 : ℕ):ℝ) ≤ 25*(l:ℝ)^2 := by push_cast; nlinarith
  have hr : ((4*T : ℕ):ℝ)/(T*l^10 : ℕ) = 4/(l:ℝ)^10 := by push_cast; field_simp
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h1 : slip T (T*l^10) ((4*l+1)^2) l ≤ 8 * (37500000/(l:ℝ)^2)^l := by
    unfold slip
    rw [hr, pow_mul, mul_assoc (8*1:ℝ), ← mul_pow]
    rw [show (8*1:ℝ) = 8 by norm_num]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ l) (by norm_num)
    calc _ ≤ (2*(25*(l:ℝ)^2))^3 * (3*(25*(l:ℝ)^2)*(4/(l:ℝ)^10)) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : (4*(T*l^10:ℕ):ℝ)^5 ≤ 32768 * (32^l * (l:ℝ)^50) := by
    push_cast
    calc (4*(T*(l:ℝ)^10))^5 ≤ (4*(2^(l+1)*(l:ℝ)^10))^5 := by gcongr
      _ = 32768 * (((2:ℝ)^l)^5 * (l:ℝ)^50) := by rw [pow_succ]; ring
      _ = _ := by rw [← pow_mul, mul_comm l 5, pow_mul]; norm_num
  have h3 : (2*(4*l+1:ℕ)+1 : ℝ) ≤ 11*l := by push_cast; linarith
  have h4 : (32:ℝ)^l * (37500000/(l:ℝ)^2)^l ≤ (1/2)^l := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ l
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h0 := slip_nonneg T (T*l^10) ((4*l+1)^2) l
  calc _ ≤ K * (11*l) * (32768 * (32^l * (l:ℝ)^50)) * (8 * (37500000/(l:ℝ)^2)^l) := by
        gcongr
    _ = K*11*32768*8 * ((l:ℝ)^51 * (32^l * (37500000/(l:ℝ)^2)^l)) := by ring
    _ ≤ K*11*32768*8 * ((l:ℝ)^51 * (1/2)^l) := by gcongr
    _ ≤ 1 := hl

/-- The first line of ward/peak.md (1), with logarithmic powers. -/
theorem peak (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      c * (axial i j ν (T * Nat.log 2 T ^ 11) / axial i j ν T)^2 /
        ((T:ℝ)^4 * (Nat.log 2 T : ℝ)^42) ≤ flow i j ν T := by
  obtain ⟨C,hC,hc⟩ := contact hN h hij
  obtain ⟨a,ha,hl⟩ := axial_lower hN h i j
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (2^b)).mono fun T hT =>
      Nat.le_log_of_pow_le one_lt_two hT
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (hlog.eventually
    ((slip_small (32*C/a) (by positivity)).and (eventually_ge_atTop 100000)))
  refine ⟨(1/(2*(11*(C*16))))^2,by positivity,max T₀ 1,fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hs,hlam⟩ := hT₀ T ((le_max_left _ _).trans hT)
  replace hs := hs T hT1 (Nat.lt_pow_succ_log_self one_lt_two T)
  set l := Nat.log 2 T
  set p := T*l^10 with hp
  have hl1 : (100000:ℝ) ≤ l := by exact_mod_cast hlam
  have hl0 : (0:ℝ) < l := by linarith
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT1
  have hpR : (p:ℝ) = T*(l:ℝ)^10 := by rw [hp]; push_cast; ring
  have hp1 : 1 ≤ p := Nat.mul_pos hT1 (Nat.pow_pos (by omega))
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
  have hX : (((4*l+1)^2 : ℕ):ℝ) ≤ 25*(l:ℝ)^2 := by push_cast; nlinarith
  have hl8 : (100000:ℝ) ≤ (l:ℝ)^8 := hl1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hl10 : (l:ℝ)^10 = l^8*l^2 := by ring
  have g1 : 3*T + 8*((4*l+1)^2*T) ≤ 2*p := by
    have : (3*T + 8*(((4*l+1)^2 : ℕ)*T) : ℝ) ≤ 2*p := by
      rw [hpR, hl10]
      have h1 : (3:ℝ) + 8*(25*(l:ℝ)^2) ≤ 2*(l^8*l^2) := by nlinarith [sq_nonneg (l:ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hT0.le, mul_le_mul_of_nonneg_right hX hT0.le]
    exact_mod_cast this
  have g2 : Real.exp 1 * ((4*l+1)^2 : ℕ) * ((4*T : ℕ)/p : ℝ) ≤ 1/2 := by
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hr : ((4*T : ℕ):ℝ)/p = 4/(l:ℝ)^10 := by rw [hpR]; push_cast; field_simp
    rw [hr]
    calc _ ≤ 3*(25*(l:ℝ)^2)*(4/(l:ℝ)^10) := by gcongr
      _ = 300/(l:ℝ)^8 := by field_simp; ring
      _ ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hm := hc T p (4*l+1) l hT1 (by omega) (by omega) hp1 g1 g2
  set g := axial i j ν
  set M : ℝ := 2*((4*l+1 : ℕ):ℝ)+1
  have hM : M ≤ 11*l := by simp only [M]; push_cast; linarith
  have hM0 : 0 ≤ M := by positivity
  have hgT : 0 < g T := (by positivity : (0:ℝ) < a/(T:ℝ)^2).trans_le (hl T hT1)
  have hg4 : a/(4*(4*p):ℝ)^2 ≤ g (4*(4*p)) := by
    have := hl (4*(4*p)) (by omega)
    push_cast at this
    exact this
  have herr : M * (C*(4*p:ℝ)^3*slip T p ((4*l+1)^2) l) ≤ g (4*(4*p)) / 2 := by
    have : M * (C*(4*p:ℝ)^3*slip T p ((4*l+1)^2) l) =
        a/(4*(4*p):ℝ)^2/2 * (32*C/a * M * (4*p:ℝ)^5 * slip T p ((4*l+1)^2) l) := by
      field_simp; ring
    rw [this]
    refine (mul_le_of_le_one_right (by positivity) hs).trans ?_
    linarith
  set s := Real.sqrt (flow i j ν T)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hmain : g (4*(4*p)) ≤ 2*(11*(C*16)) * ((T:ℝ)^2*(l:ℝ)^21) * s * g T := by
    have h1 : g (4*(4*p)) ≤ 2*(M*(C*(4*p:ℝ)^2*s*g T)) := by
      rw [mul_add] at hm
      linarith
    refine h1.trans ?_
    calc _ ≤ 2*((11*l)*(C*(4*p:ℝ)^2*s*g T)) := by gcongr
      _ = _ := by rw [hpR]; ring
  have hanti : g (T*l^11) ≤ g (4*(4*p)) := by
    refine axial_antitone h i j ?_
    rw [hp, pow_succ]
    nlinarith [Nat.mul_le_mul_left (T*l^10) (show 16 ≤ l by omega)]
  have hratio : g (T*l^11)/g T ≤ 2*(11*(C*16)) * ((T:ℝ)^2*(l:ℝ)^21) * s := by
    rw [div_le_iff₀ hgT]
    exact hanti.trans hmain
  have hr0 : 0 ≤ g (T*l^11)/g T := div_nonneg (axial_nonneg h i j _) hgT.le
  have hsq := pow_le_pow_left₀ hr0 hratio 2
  rw [mul_pow, Real.sq_sqrt (flow_nonneg h hij hT1)] at hsq
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (1/(2*(11*(C*16))))^2 *
        ((2*(11*(C*16)) * ((T:ℝ)^2*(l:ℝ)^21))^2 * flow i j ν T) := by gcongr
    _ = _ := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
