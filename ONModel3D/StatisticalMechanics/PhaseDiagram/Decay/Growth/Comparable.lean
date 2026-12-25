module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Envelope

/-! The ordinary and the double axial values at a record of the second charge are
comparable with their values at all fixed multiples, twoplane/envelope.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

/-- A bounded ratio over one step of a log-convex sequence persists. -/
theorem extend {f : ℕ → ℝ} (hp : ∀ r, 0 < f r)
    (hc : ∀ r d, f (r + d) ^ 2 ≤ f r * f (r + 2 * d)) {a δ : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : f a ≤ K * f (a + δ)) (n : ℕ) : f a ≤ K ^ n * f (a + n * δ) := by
  have step (n : ℕ) : f (a + n * δ) ≤ K * f (a + (n + 1) * δ) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hh := hc (a + n * δ) δ
      rw [show a + n * δ + δ = a + (n + 1) * δ by ring,
        show a + n * δ + 2 * δ = a + (n + 1 + 1) * δ by ring] at hh
      have hx := hp (a + (n + 1) * δ)
      have hy := hp (a + (n + 1 + 1) * δ)
      have := mul_le_mul_of_nonneg_right ih hy.le
      exact le_of_mul_le_mul_left (by nlinarith) hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (step n) (by positivity))

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {ρ : ℝ}

theorem Profile.double_sq (p : Profile i j ν) (r : ℕ) :
    double i j ν r ^ 2 = charge i j 2 ν (axis r) := by
  have h := p.nonneg {0,0} {axis r,axis r}
  rw [p.two,sub_zero] at h
  exact Real.sq_sqrt h

/-- Two opposite double labels at a record bound the ordinary value inside by the
value at a quarter of the radius. -/
theorem inner_value (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν)
    (hρ : 0 ≤ ρ) (C₀ : ℝ) (k : ℕ) : ∃ (M : ℕ) (K : ℝ), 256 ≤ M ∧ k ≤ M ∧ 1 ≤ K ∧
      ∀ R : ℕ, 64 * M ≤ R → IsRecord (double i j ν) ρ C₀ R →
        axial i j ν (R / M) ≤ K * axial i j ν (R / 4) := by
  obtain ⟨M,C,s,hM,hk,hC,hs,hT⟩ := long_table (σ := 2 * ρ + 2) e q p hρ (by linarith) 2 k
  let A : ℝ := 256 * M
  have hM' : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let K := max 1 (C * C₀ ^ 2 * A ^ (2 * ρ))
  refine ⟨M,K,hM,hk,le_max_left _ _,fun R hR h => ?_⟩
  obtain ⟨h₁,h₂,h₃,-⟩ := hs R hR
  let r := s R
  have hb := p.double_pos R
  have hC₀ : 0 ≤ C₀ := by
    have := h R (by omega) le_rfl
    rw [div_self (by exact_mod_cast (by omega : R ≠ 0)),Real.one_rpow,mul_one] at this
    by_contra hn
    push Not at hn
    nlinarith
  have hgr := p.pos r
  have hg₄ := p.pos (R / 4)
  have hr₀ : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < s R)
  have hr₁ : (0:ℝ) < (r / 64 : ℕ) := by exact_mod_cast (by omega : 0 < s R / 64)
  let T : ℝ := ((R / M : ℕ) : ℝ) / r
  have hT₁ : 1 ≤ T := by
    rw [one_le_div hr₀]; exact_mod_cast h₂
  have hbound := hT (I := Bool) (O := Empty) (fun a => cond a (axis R) 0) Empty.elim (fun _ => R)
    Empty.elim (fun _ => hR) (by
      rintro (_ | _) (_ | _) hab
      · exact (hab rfl).elim
      · simp [radius_neg]
      · simp
      · exact (hab rfl).elim) (fun _ o => o.elim) (fun o => o.elim) (fun o => o.elim)
      (fun o => o.elim) {false} {true} ∅ ∅ (by simp) (by simp) (by simp)
  have hl : table i j ν (doubled (fun a => cond a (axis R) 0) Empty.elim {false} ∅)
      (doubled (fun a => cond a (axis R) 0) Empty.elim {true} ∅) = double i j ν R ^ 2 := by
    rw [p.double_sq,← sub_zero (axis R),← p.two,sub_zero]
    rfl
  rw [hl,Finset.prod_union (by simp)] at hbound
  simp only [Finset.prod_singleton,Finset.empty_union,Finset.prod_empty,mul_one] at hbound
  have ha : assisted i j ν R (s R) * assisted i j ν R (s R) =
      double i j ν (r / 64) ^ 2 * axial i j ν (R / 4) / axial i j ν r := by
    rw [assisted,div_mul_div_comm,Real.mul_self_sqrt hgr.le,mul_mul_mul_comm,
      Real.mul_self_sqrt hg₄.le,← sq]
  rw [ha] at hbound
  have hrec : double i j ν (r / 64) ^ 2 ≤ C₀ ^ 2 * (A * T) ^ (2 * ρ) * double i j ν R ^ 2 := by
    have hh := h (r / 64) (by omega) ((Nat.div_le_self _ _).trans (h₂.trans (Nat.div_le_self _ _)))
    have hq : (R:ℝ) / (r / 64 : ℕ) ≤ A * T := by
      rw [show A * T = 256 * M * ((R / M : ℕ) : ℝ) / r by unfold A T; ring,
        div_le_div_iff₀ hr₁ hr₀]
      have hR₂ : R ≤ 2 * (M * (R / M)) := by
        have := Nat.div_add_mod R M
        have := Nat.mod_lt R (by omega : 0 < M)
        have : M * 1 ≤ M * (R / M) := Nat.mul_le_mul_left M (by omega)
        omega
      have hr₂ : r ≤ 128 * (r / 64) := by unfold r; omega
      have := Nat.mul_le_mul hR₂ hr₂
      calc (R:ℝ) * r ≤ ((2 * (M * (R / M))) * (128 * (r / 64)) : ℕ) := by exact_mod_cast this
        _ = 256 * M * ((R / M : ℕ) : ℝ) * (r / 64 : ℕ) := by push_cast; ring
    have hz := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hq hρ) hC₀) hb.le)
    refine (pow_le_pow_left₀ (p.double_pos _).le hz 2).trans_eq ?_
    rw [mul_pow,mul_pow,← Real.rpow_natCast ((A * T) ^ ρ),← Real.rpow_mul (by positivity)]
    push_cast
    rw [mul_comm ρ 2]
  have hmain : axial i j ν r ≤ C * C₀ ^ 2 * (A * T) ^ (2 * ρ) * axial i j ν (R / 4) := by
    have h₄ : double i j ν R ^ 2 * axial i j ν r ≤
        double i j ν R ^ 2 * (C * C₀ ^ 2 * (A * T) ^ (2 * ρ) * axial i j ν (R / 4)) := by
      rw [← mul_div_assoc,le_div_iff₀ hgr] at hbound
      refine hbound.trans ?_
      calc C * (double i j ν (r / 64) ^ 2 * axial i j ν (R / 4))
          ≤ C * (C₀ ^ 2 * (A * T) ^ (2 * ρ) * double i j ν R ^ 2 * axial i j ν (R / 4)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h₄ (by positivity)
  have hTp : (0:ℝ) < T ^ (2 * ρ) := Real.rpow_pos_of_pos (by linarith) _
  have h₅ : T ^ (2 * ρ) * axial i j ν (R / M) ≤ T ^ (2 * ρ) *
      (C * C₀ ^ 2 * A ^ (2 * ρ) * axial i j ν (R / 4)) := by
    have hx : T ^ (2 * ρ) ≤ T ^ (2 * ρ + 2) := Real.rpow_le_rpow_of_exponent_le hT₁ (by linarith)
    refine ((mul_le_mul_of_nonneg_right hx (p.pos _).le).trans (h₃.trans hmain)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by linarith)]
    ring
  exact (le_of_mul_le_mul_left h₅ hTp).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hg₄.le)

/-- Comparability of both axial values at the fixed multiples of a record. -/
theorem comparable (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν)
    (hρ : 0 ≤ ρ) (C₀ : ℝ) (Λ : ℕ) : ∃ (K : ℝ) (R₀ : ℕ), 1 ≤ K ∧ 1 ≤ R₀ ∧
      ∀ R : ℕ, R₀ ≤ R → IsRecord (double i j ν) ρ C₀ R → ∀ t : ℕ, R ≤ Λ * t → t ≤ Λ * R →
        axial i j ν t ≤ K * axial i j ν R ∧ axial i j ν R ≤ K * axial i j ν t ∧
        double i j ν t ≤ K * double i j ν R ∧ double i j ν R ≤ K * double i j ν t := by
  obtain ⟨M,K₁,hM,hΛ,hK₁,h₁⟩ := inner_value e q p hρ C₀ Λ
  let K₂ := max 1 (C₀ * (3:ℝ) ^ ρ)
  let K := max (K₁ ^ (8 * Λ)) (max (K₂ ^ (2 * Λ)) (max 1 (C₀ * (Λ:ℝ) ^ ρ)))
  have hK₂ : 1 ≤ K₂ := le_max_left _ _
  have k₁ : K₁ ^ (8 * Λ) ≤ K := le_max_left _ _
  have k₂ : K₂ ^ (2 * Λ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k₃ : 1 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have k₄ : C₀ * (Λ:ℝ) ^ ρ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,64 * M,k₃,by omega,fun R hR h t ht hu => ?_⟩
  have hΛ₀ : 0 < Λ := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at ht; omega
  have ht₀ : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at ht; omega
  have hb := p.double_pos R
  have hC₀ : 0 ≤ C₀ := by
    have := h R (by omega) le_rfl
    rw [div_self (by exact_mod_cast (by omega : R ≠ 0)),Real.one_rpow,mul_one] at this
    by_contra hn
    push Not at hn
    nlinarith
  have hself : R ≤ Λ * R := Nat.le_mul_of_pos_left R hΛ₀
  have hlow : R / M ≤ t := by
    refine (Nat.div_le_div_left hΛ hΛ₀).trans (Nat.div_le_of_le_mul ht)
  have hR₄ : R / M ≤ R / 256 := Nat.div_le_div_left hM (by norm_num)
  have outer (t : ℕ) (hu : t ≤ Λ * R) : axial i j ν (R / M) ≤ K * axial i j ν t := by
    have hd : R / M + (R / 4 - R / M) = R / 4 := by omega
    have hx := extend p.pos p.convex (a := R / M) (δ := R / 4 - R / M) (by linarith : 0 ≤ K₁)
      (by rw [hd]; exact h₁ R hR h) (8 * Λ)
    refine hx.trans (mul_le_mul k₁ (p.anti ?_) (p.pos _).le (by linarith))
    have h8 : R ≤ 8 * (R / 4 - R / M) := by omega
    calc t ≤ Λ * R := hu
      _ ≤ Λ * (8 * (R / 4 - R / M)) := Nat.mul_le_mul_left Λ h8
      _ = 8 * Λ * (R / 4 - R / M) := by ring
      _ ≤ _ := Nat.le_add_left _ _
  refine ⟨(p.anti hlow).trans (outer R hself),
    (p.anti (Nat.div_le_self R M)).trans (outer t hu),?_,?_⟩
  · rcases le_total R t with hRt | hRt
    · exact (p.double_anti hRt).trans (le_mul_of_one_le_left hb.le k₃)
    · refine (h t ht₀ hRt).trans (mul_le_mul_of_nonneg_right (le_trans ?_ k₄) hb.le)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hρ) hC₀
      rw [div_le_iff₀ (by exact_mod_cast ht₀)]
      exact_mod_cast ht
  · have hd : R / 2 + (R - R / 2) = R := by omega
    have hin : double i j ν (R / 2) ≤ K₂ * double i j ν (R / 2 + (R - R / 2)) := by
      rw [hd]
      refine (h (R / 2) (by omega) (Nat.div_le_self _ _)).trans
        (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hb.le)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hρ) hC₀
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < R / 2))]
      exact_mod_cast (by omega : R ≤ 3 * (R / 2))
    have hx := extend p.double_pos p.double_convex (a := R / 2) (δ := R - R / 2)
      (by linarith : 0 ≤ K₂) hin (2 * Λ)
    refine (p.double_anti (Nat.div_le_self R 2)).trans (hx.trans
      (mul_le_mul k₂ (p.double_anti ?_) (p.double_pos _).le (by linarith)))
    have h2 : R ≤ 2 * (R - R / 2) := by omega
    calc t ≤ Λ * R := hu
      _ ≤ Λ * (2 * (R - R / 2)) := Nat.mul_le_mul_left Λ h2
      _ = 2 * Λ * (R - R / 2) := by ring
      _ ≤ _ := Nat.le_add_left _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
