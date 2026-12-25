module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The rank integral pays for all layers with a fixed fraction left,
positive/rankgraph.md (3), for abstract monotone rank and contraction numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer

open MeasureTheory


/-- The reduced scale of the layer `j ≥ 1`. -/
def lower (M : ℝ) (j : ℕ) : ℝ := M ^ (j-1)

/-- The enlarged scale of the layer `j`, with the reserve `M ^ e`. -/
def upper (M R ε : ℝ) (e j : ℕ) : ℝ := M ^ e * M ^ j * (R / M ^ j) ^ ε

theorem lower_eq {M : ℝ} (hM : 1 < M) {j : ℕ} (hj : 1 ≤ j) :
    lower M j = Real.exp (((j:ℝ)-1) * Real.log M) := by
  have h : ((j-1:ℕ):ℝ) = (j:ℝ)-1 := by push_cast [Nat.cast_sub hj]; ring
  rw [lower, ← h, mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]

theorem upper_eq {M R : ℝ} (hM : 1 < M) (hR : 1 ≤ R) (ε : ℝ) (e j : ℕ) : upper M R ε e j =
    Real.exp (e * Real.log M + ε * Real.log R + (1-ε) * (j * Real.log M)) := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by linarith
  have h : ∀ k : ℕ, M ^ k = Real.exp (k * Real.log M) := fun k => by
    rw [mul_comm, ← Real.rpow_def_of_pos hM0, Real.rpow_natCast]
  rw [upper, Real.rpow_def_of_pos (by positivity), Real.log_div hR0.ne' (by positivity), Real.log_pow,
    h e, h j, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem layer_room {M R ε : ℝ} (hM : 1 < M) (hR : 1 ≤ R) (hε0 : 0 ≤ ε) (hε1 : ε < 1) {e J : ℕ}
    (he : 1 ≤ e) (h : upper M R ε e J ≤ R) : ((J:ℝ)+1) * Real.log M ≤ Real.log R := by
  have hR0 : 0 < R := by linarith
  have ht : 0 < Real.log M := Real.log_pos hM
  rw [upper_eq hM hR, ← Real.le_log_iff_exp_le hR0] at h
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have h1 : Real.log M ≤ (1-ε) * (Real.log R - J * Real.log M) := by nlinarith
  have h2 : 0 ≤ Real.log R - J * Real.log M := by
    by_contra hn
    nlinarith [mul_pos (sub_pos.mpr hε1) (neg_pos.mpr (not_le.mp hn))]
  nlinarith

/-- The rank integral pays for arbitrary numbers `a j` of the layers below a fixed fraction of the
rank, for the differences of the contractions and for their integral. -/
theorem layer_charge_free {M R ρ ε N : ℝ} {e J : ℕ} (hM : 1 < M) (hR : 1 ≤ R) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1.0001) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/10^6) (he : 1 ≤ e) (he' : e ≤ 11)
    {r c : ℝ → ℝ} (hr : Monotone r) (hc : Monotone c) (hc0 : ∀ w, 0 ≤ c w) (hcr : ∀ w, 3 * c w ≤ r w)
    (hrN : ∀ w, r w ≤ 3 * N) {a : ℕ → ℝ} (hJ : ∀ j ∈ Finset.Icc 1 J, upper M R ε e j ≤ R)
    (ha : ∀ j ∈ Finset.Icc 1 J, a j ≤ 0.9977 * r (upper M R ε e j)) :
    Real.log M * ∑ j ∈ Finset.Icc 1 J, (a j + 4 * ρ * (c (upper M R ε e j) - c (lower M j))) +
        2 * ε * ∫ w in (1:ℝ)..R, c w / w ≤
      (1 - 1/10^4) * (∫ w in (1:ℝ)..R, r w / w) + 100 * N * Real.log M := by
  have ht : 0 < Real.log M := Real.log_pos hM
  have hT : 0 ≤ Real.log R := Real.log_nonneg hR
  have hr' : Monotone fun x => r (Real.exp x) := hr.comp Real.exp_monotone
  have hc' : Monotone fun x => c (Real.exp x) := hc.comp Real.exp_monotone
  have hr0 : ∀ w, 0 ≤ r w := fun w => by linarith [hc0 w, hcr w]
  have hN : 0 ≤ N := by linarith [hr0 0, hrN 0]
  rw [integral_log hR, integral_log hR]
  set t := Real.log M
  set T := Real.log R
  set A := ∫ x in (0:ℝ)..T, r (Real.exp x)
  set C := ∫ x in (0:ℝ)..T, c (Real.exp x)
  have hC0 : 0 ≤ C := integral_nonneg_of (fun x => hc0 _) hT
  have hCA : 3 * C ≤ A := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT (hc'.intervalIntegrable.const_mul 3)
      hr'.intervalIntegrable fun x _ => hcr _
  have hNt : 0 ≤ N * t := by positivity
  have hεC : ε * C ≤ 1/10^6 * C := mul_le_mul_of_nonneg_right hε hC0
  rcases Nat.eq_zero_or_pos J with rfl | hJ0
  · simp only [Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty, mul_zero, zero_add]
    nlinarith
  have hε1 : ε < 1 := by linarith [(by norm_num : (1:ℝ)/10^6 < 1)]
  have hroom : ((J:ℝ)+1) * t ≤ T := layer_room hM hR hε0 hε1 he (hJ J (Finset.mem_Icc.mpr ⟨hJ0, le_rfl⟩))
  have S1 := enlarged_layer_le hr' (fun x => hr0 _) (fun x => hrN _) ht hε0 hε1
    (Nat.cast_nonneg (α := ℝ) e) hroom
  have S2 := difference_sum_le hc' (fun x => hc0 _) (B := N) (fun x => by linarith [hcr (Real.exp x), hrN (Real.exp x)])
    ht hε0 hε1 (Nat.cast_nonneg (α := ℝ) e) hJ0 hroom
  have hterm : ∀ j ∈ Finset.Icc 1 J, t * (a j + 4 * ρ * (c (upper M R ε e j) - c (lower M j))) ≤
      0.9977 * (t * r (Real.exp (e*t + ε*T + (1-ε)*(j*t)))) +
      4 * ρ * (t * (c (Real.exp (e*t + ε*T + (1-ε)*(j*t))) - c (Real.exp (((j:ℝ)-1)*t)))) := by
    intro j hj
    rw [← upper_eq hM hR, ← lower_eq hM (Finset.mem_Icc.mp hj).1]
    have := mul_le_mul_of_nonneg_left (ha j hj) ht.le
    linarith
  rw [Finset.mul_sum]
  refine (add_le_add_left (Finset.sum_le_sum hterm) _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (0.9977:ℝ), ← Finset.mul_sum _ _ (4*ρ)]
  set X := (1-ε)⁻¹
  have hX0 : 0 ≤ X := inv_nonneg.mpr (by linarith)
  have hX : X ≤ 1.000002 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    refine le_trans ?_ (sub_le_sub_left hε 1)
    norm_num
  have hA0 : 0 ≤ A := by linarith
  have he1 : (e:ℝ) ≤ 11 := by exact_mod_cast he'
  have he0 : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have b1 : X * (A + 3*N*(e*t)) ≤ 1.000002 * (A + 33 * (N*t)) := by
    refine mul_le_mul hX ?_ (by positivity) (by norm_num)
    nlinarith
  have hXe : X * e + 2 ≤ 13.001 := by nlinarith
  have b2 : ε * X * C + N * t * (X * e + 2) ≤ 1/10^5 * C + 13.001 * (N*t) := by
    have : ε * X ≤ 1/10^5 := (mul_le_mul hε hX hX0 (by positivity)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_right this hC0
    have := mul_le_mul_of_nonneg_left hXe hNt
    linarith
  have hD0 : 0 ≤ 1/10^5 * C + 13.001 * (N*t) := by positivity
  have b3 := mul_le_mul_of_nonneg_left (S2.trans b2) (by positivity : 0 ≤ 4 * ρ)
  have b4 : 4 * ρ * (1/10^5 * C + 13.001 * (N*t)) ≤ 4.0004 * (1/10^5 * C + 13.001 * (N*t)) :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  have b5 := mul_le_mul_of_nonneg_left (S1.trans b1) (by norm_num : (0:ℝ) ≤ 0.9977)
  linarith

/-- rankgraph.md (3). The number `N` bounds the vertices, `c` is the number of contractions,
`r` is the rank of the small rows. The layers satisfy the rank bound of the partners. -/
theorem layer_charge {M R ρ ε N : ℝ} {e J : ℕ} (hM : 1 < M) (hR : 1 ≤ R) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1.0001) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/10^6) (he : 1 ≤ e) (he' : e ≤ 11)
    {r c : ℝ → ℝ} (hr : Monotone r) (hc : Monotone c) (hc0 : ∀ w, 0 ≤ c w) (hcr : ∀ w, 3 * c w ≤ r w)
    (hrN : ∀ w, r w ≤ 3 * N) {g b h : ℕ → ℝ} (hb : ∀ j ∈ Finset.Icc 1 J, 0 ≤ b j)
    (hh : ∀ j ∈ Finset.Icc 1 J, 0 ≤ h j) (hJ : ∀ j ∈ Finset.Icc 1 J, upper M R ε e j ≤ R)
    (hg : ∀ j ∈ Finset.Icc 1 J, 3 * g j ≤ c (lower M j))
    (hrank : ∀ j ∈ Finset.Icc 1 J, 3 * c (lower M j) + (2 + 1/200) * b j + (1 + 1/10) * h j ≤
      r (upper M R ε e j)) :
    Real.log M * ∑ j ∈ Finset.Icc 1 J, (2 * ρ * (c (lower M j) + g j + b j +
        2 * (c (upper M R ε e j) - c (lower M j))) + ρ * h j) + 2 * ε * ∫ w in (1:ℝ)..R, c w / w ≤
      (1 - 1/10^4) * (∫ w in (1:ℝ)..R, r w / w) + 100 * N * Real.log M := by
  refine le_of_eq_of_le ?_ (layer_charge_free hM hR hρ0 hρ hε0 hε he he' hr hc hc0 hcr hrN
    (a := fun j => 2 * ρ * (c (lower M j) + g j + b j) + ρ * h j) hJ fun j hj => ?_)
  · congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h1 := hrank j hj
    have h2 := hg j hj
    have h3 := hb j hj
    have h4 := hh j hj
    have h5 := hc0 (lower M j)
    have e1 : ρ * (3 * g j) ≤ ρ * c (lower M j) := mul_le_mul_of_nonneg_left h2 hρ0
    have e2 : ρ * c (lower M j) ≤ 1.0001 * c (lower M j) := mul_le_mul_of_nonneg_right hρ h5
    have e3 : ρ * b j ≤ 1.0001 * b j := mul_le_mul_of_nonneg_right hρ h3
    have e4 : ρ * h j ≤ 1.0001 * h j := mul_le_mul_of_nonneg_right hρ h4
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer
end
