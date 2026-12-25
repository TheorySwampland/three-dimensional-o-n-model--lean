module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Profile
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Riemann

/-! The Laplacian of a one-sided window has a negligible two-point function
with every site on the other side, in the Newton limit, tensor/apply.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter MeasureTheory Set
open Growth (table Profile)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian compact_laplacian)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (continuous_laplacian)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ → ℕ}
  {φ : Space → ℝ} {k : Fin 3} {e : ℤ} {c c' : ℝ} {L : ℕ}

theorem point_apply (r : ℕ) (x : Site) (l : Fin 3) : point r x l = (x l : ℝ) / r := rfl

theorem point_sub (r : ℕ) (x y : Site) : point r (x - y) = point r x - point r y := by
  ext l
  simp [point_apply,sub_div]

theorem abs_apply_le (x : Space) (l : Fin 3) : |x l| ≤ ‖x‖ := PiLp.norm_apply_le x l

theorem norm_le_of_apply {x : Space} {b : ℝ} (hb : 0 ≤ b) (h : ∀ l, |x l| ≤ b) :
    ‖x‖ ≤ 2 * b := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have hs (l : Fin 3) : ‖x l‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h l) 2
  nlinarith [hs 0,hs 1,hs 2,sq_nonneg b]

theorem norm_point_le {r : ℕ} (hr : 0 < r) {x : Site} (hx : x ∈ box (L * r)) :
    ‖point r x‖ ≤ 2 * L := by
  refine norm_le_of_apply (Nat.cast_nonneg _) fun l => ?_
  have h := (Pressure.box_mem_iff x _).mp hx l
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hr']
  have h' : |((x l : ℤ) : ℝ)| ≤ ((L * r : ℕ) : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  exact_mod_cast h'

theorem card_box_le (hL : 1 ≤ L) {r : ℕ} (hr : 1 ≤ r) :
    ((box (L * r)).card : ℝ) ≤ 27 * L ^ 3 * r ^ 3 := by
  have h : (box (L * r)).card ≤ (3 * (L * r)) ^ 3 := by
    rw [Pressure.box_card]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul hL hr]) 3
  refine (Nat.cast_le.mpr h).trans_eq ?_
  push_cast
  ring

theorem exists_bound (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, |laplacian φ x| ≤ K := by
  obtain ⟨K,hK⟩ := (compact_laplacian hc).exists_bound_of_continuous (continuous_laplacian hφ)
  exact ⟨max K 1,le_max_right _ _,fun x => (hK x).trans (le_max_left _ _)⟩

theorem charge_bound (hK : IsNewtonian i j ν R) (p : Profile i j ν) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n in atTop, ∀ x : Site, a ≤ ‖point (R n) x‖ → ‖point (R n) x‖ ≤ b →
      charge i j 1 ν x ≤ (a⁻¹ + 1) * axial i j ν (R n) := by
  filter_upwards [hK a b 1 ha one_pos] with n hn x hx hx'
  have h := (abs_le.mp (hn x hx hx')).2
  rw [← div_le_iff₀ (p.pos _)]
  have := inv_anti₀ ha hx
  linarith

/-- The sums of a bounded window against the charges and against the Newton kernel agree at the
points beyond a plane. -/
theorem row_newton (p : Profile i j ν) (hK : IsNewtonian i j ν R) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} {K : ℝ} (hK0 : 0 < K) (hKb : ∀ x, |f x| ≤ K) (hL : 1 ≤ L)
    (he : e = 1 ∨ e = -1) (hk : ∀ x, f x ≠ 0 → c ≤ e * x k) (hcc : c' < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ box (L * R n), (e:ℝ) * y k ≤ c' * R n →
      |∑ u ∈ box (L * R n), f (point (R n) u) * charge i j 1 ν (y - u) -
        axial i j ν (R n) * ∑ u ∈ box (L * R n), f (point (R n) u) *
          ‖point (R n) u - point (R n) y‖⁻¹| ≤ ε * ((R n)^3 * axial i j ν (R n)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  let δ : ℝ := ε / (K * (27 * L ^ 3))
  have hδ : 0 < δ := by positivity
  filter_upwards [hK (c - c') (4 * L) δ (sub_pos.mpr hcc) hδ,hR.eventually_ge_atTop 1]
    with n h2 hn y hy hy'
  set r := R n
  set g := axial i j ν r
  have hg : 0 < g := p.pos _
  have hr : (0:ℝ) < r := by exact_mod_cast hn
  have hy1 : (e:ℝ) * point r y k ≤ c' := by
    change (e:ℝ) * ((y k : ℝ) / r) ≤ c'
    rw [← mul_div_assoc,div_le_iff₀ hr]
    exact hy'
  have hterm (u : Site) (hu : u ∈ box (L * r)) :
      |f (point r u) * charge i j 1 ν (y - u) -
        g * (f (point r u) * ‖point r u - point r y‖⁻¹)| ≤ K * δ * g := by
    by_cases h0 : f (point r u) = 0
    · rw [h0]
      simp only [zero_mul,mul_zero,sub_zero,abs_zero]
      positivity
    · have hlow : c - c' ≤ ‖point r (y - u)‖ := by
        have h3 := abs_apply_le (point r (y - u)) k
        have h4 : (e:ℝ) * point r u k - e * point r y k ≤ |point r (y - u) k| := by
          rw [point_sub]
          rcases he with rfl | rfl
          · refine le_trans (le_of_eq ?_) (neg_le_abs _)
            simp
          · refine le_trans (le_of_eq ?_) (le_abs_self _)
            simp
            ring
        linarith [hk _ h0]
      have hup : ‖point r (y - u)‖ ≤ 4 * L := by
        rw [point_sub]
        linarith [norm_sub_le (point r y) (point r u),norm_point_le hn hy,norm_point_le hn hu]
      have h3 := h2 (y - u) hlow hup
      have he' : charge i j 1 ν (y - u) - g * ‖point r u - point r y‖⁻¹ =
          g * (charge i j 1 ν (y - u) / g - ‖point r (y - u)‖⁻¹) := by
        rw [point_sub,norm_sub_rev (point r y),mul_sub,mul_div_cancel₀ _ hg.ne']
      rw [show f (point r u) * charge i j 1 ν (y - u) -
        g * (f (point r u) * ‖point r u - point r y‖⁻¹) = f (point r u) *
          (charge i j 1 ν (y - u) - g * ‖point r u - point r y‖⁻¹) by ring,he',abs_mul,abs_mul,
        abs_of_pos hg]
      calc |f (point r u)| * (g * _) ≤ K * (g * δ) := by
            gcongr
            exact hKb _
        _ = _ := by ring
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard := card_box_le hL hn
  refine hsum.trans ?_
  calc _ ≤ 27 * L ^ 3 * r ^ 3 * (K * δ * g) := by gcongr
    _ = _ := by
      unfold δ
      field_simp

theorem row_small (p : Profile i j ν) (hK : IsNewtonian i j ν R) (hR : Tendsto R atTop atTop)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hL : 1 ≤ L)
    (hs : tsupport φ ⊆ Metric.ball 0 L) (he : e = 1 ∨ e = -1)
    (hk : ∀ x ∈ tsupport φ, c ≤ e * x k) (hcc : c' < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ box (L * R n), (e:ℝ) * y k ≤ c' * R n →
      |∑ u ∈ box (L * R n), laplacian φ (point (R n) u) * charge i j 1 ν (y - u)| ≤
        ε * ((R n)^3 * axial i j ν (R n)) := by
  obtain ⟨K,hK1,hKb⟩ := exists_bound hφ hc
  let Y : Set Space := {y | (e:ℝ) * y k ≤ c'} ∩ Metric.closedBall 0 (2 * L)
  have hY : IsCompact Y := (isCompact_closedBall _ _).inter_left
    (isClosed_le (by fun_prop) continuous_const)
  have hd : Disjoint Y (tsupport φ) := disjoint_left.mpr fun y hy h =>
    absurd ((hk y h).trans hy.1) (not_le.mpr hcc)
  filter_upwards [hR.eventually (laplacian_sum_small hφ hc hY hd hs (half_pos hε)),
    row_newton p hK hR (one_pos.trans_le hK1) hKb hL he
      (fun x hx => hk x (by_contra fun h => hx (laplacian_eq_zero h))) hcc (half_pos hε),
    hR.eventually_ge_atTop 1] with n h1 h2 hn y hy hy'
  have hg := p.pos (R n)
  have hr : (0:ℝ) < R n := by exact_mod_cast hn
  have h5 := h1 (point (R n) y) (by
    refine ⟨?_,mem_closedBall_zero_iff.mpr (norm_point_le hn hy)⟩
    change (e:ℝ) * ((y k : ℝ) / R n) ≤ c'
    rw [← mul_div_assoc,div_le_iff₀ hr]
    exact hy')
  have h6 := h2 y hy hy'
  have h7 := abs_sub_abs_le_abs_sub (∑ u ∈ box (L * R n), laplacian φ (point (R n) u) *
    charge i j 1 ν (y - u)) (axial i j ν (R n) * ∑ u ∈ box (L * R n),
      laplacian φ (point (R n) u) * ‖point (R n) u - point (R n) y‖⁻¹)
  rw [abs_mul,abs_of_pos hg] at h7
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
