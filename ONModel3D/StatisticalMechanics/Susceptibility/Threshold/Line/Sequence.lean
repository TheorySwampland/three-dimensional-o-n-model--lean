module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Limit

/-! Along a diverging sequence of record scales the sharp backward norm
estimate passes through both subsequences. In the limiting scalar sector
it contradicts the normalization of the orthogonal remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sequence of large records with varying tests and scales. -/
structure Run (R : ℕ → Row E) (s : Rate) (J : ℕ → ℕ) (test : ℕ → E → Prop) where
  i : ℕ → ℕ
  k : ℕ → ℕ
  V : ℕ → E
  late : Tendsto i atTop atTop
  far : Tendsto k atTop atTop
  levels : ∀ n, s.t ≤ k n ∧ k n ≤ J (i n)
  history : ∀ n, (R (i n)).History s (J (i n))
  good : ∀ n, test (i n) (V n)
  norm : ∀ n, ‖V n‖ ≤ s.M
  record : ∀ n, (R (i n)).Record s (V n) (k n)
  large : ∀ n, 1 ≤ s.q^(k n) * (R (i n)).error (V n) (k n)

namespace Run

variable {R : ℕ → Row E} {s : Rate} {J : ℕ → ℕ} {test : ℕ → E → Prop}
  (u : Run R s J test)

def W (n : ℕ) := (R (u.i n)).scaled (u.V n) (u.k n)

def restrict (v : ℕ → ℕ) (hv : StrictMono v) : Run R s J test where
  i := u.i ∘ v
  k := u.k ∘ v
  V := u.V ∘ v
  late := u.late.comp hv.tendsto_atTop
  far := u.far.comp hv.tendsto_atTop
  levels n := u.levels (v n)
  history n := u.history (v n)
  good n := u.good (v n)
  norm n := u.norm (v n)
  record n := u.record (v n)
  large n := u.large (v n)

theorem unit (n : ℕ) :
    ‖(R (u.i n)).P (u.k n) (u.W n)‖ = 1 ∧
      ⟪(R (u.i n)).P (u.k n) (u.W n),(R (u.i n)).P (u.k n) (R (u.i n)).U⟫_ℝ = 0 :=
  (R (u.i n)).scaled_unit _ ((u.history n).positive (u.levels n).1 (u.levels n).2)
    (pos_of_mul_pos_right (zero_lt_one.trans_le (u.large n)) (pow_pos s.q_pos _).le)

theorem controlled (n : ℕ) : (R (u.i n)).Controlled s (u.V n) (u.W n) (u.k n) :=
  (u.history n).controlled (u.levels n).1 (u.levels n).2 (u.norm n) (u.record n) (u.large n)

theorem limit_cap {b : ℝ} (p : Channel b s.q) {w : ℕ → p.F}
    (hr : Ratios R u.i u.k b) {loss : ℕ} {l : Filter ℕ}
    (h : Matches R u.i u.k u.W p w loss l) (m : ℕ) :
    ‖w m‖ ≤ ((1+s.A) * (s.q*b)^loss) * (s.q*b)^m := by
  have heq : (1+s.A) * (s.q*b)^loss * (s.q*b)^m =
      (1+s.A) * s.q^(m+loss) * b^(m+loss) := by
    rw [mul_assoc (1+s.A) (s.q^(m+loss)), ← mul_pow, pow_add]; ring
  rw [heq]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => h.bound m c ?_
  have ht := ((hr (m+loss)).const_mul _).eventually (gt_mem_nhds hc)
  apply Filter.Eventually.filter_mono h.late
  filter_upwards [u.far.eventually (eventually_ge_atTop (s.t+(m+loss))),ht] with n hn hn'
  have he := pos_of_mul_pos_right (zero_lt_one.trans_le (u.large n)) (pow_pos s.q_pos _).le
  have hl : s.t ≤ u.k n - (m+loss) := by omega
  have hp := (u.history n).record_projection (u.levels n).2 (u.record n) he hl (Nat.sub_le ..)
  rw [show u.k n - (u.k n - (m+loss)) = m+loss by omega] at hp
  exact hp.trans (le_of_lt hn')

theorem no_limit {b : ℝ} (p : Channel b s.q) {w : ℕ → p.F} (hb : 0 < b)
    (hr : Ratios R u.i u.k b) {loss : ℕ} {l : Filter ℕ}
    (h : Matches R u.i u.k u.W p w loss l) : False := by
  have := h.active
  have hn : ‖w 0‖ = 1 := by
    refine tendsto_nhds_unique h.norm (tendsto_const_nhds.congr fun n => ?_)
    exact (u.unit n).1.symm
  have ho : ⟪w 0,p.e⟫_ℝ = 0 := by
    refine tendsto_nhds_unique h.pairing (tendsto_const_nhds.congr fun n => ?_)
    rw [(u.unit n).2, zero_div]
  rw [p.annihilate hb s.q_pos h.compatible ho (u.limit_cap p hr h),norm_zero] at hn
  exact zero_ne_one hn

end Run

/-- A uniform bound for the weighted error bounds the coefficients by
summing their successive changes back to the initial radius. -/
theorem Input.coeff_bound {s : Rate} {r : Row E} {V : E} {K : ℝ} {j k : ℕ}
    (hh : r.History s j) (hv : ‖V‖ ≤ s.M) (hK : 0 < K)
    (he : ∀ n, s.t ≤ n → n ≤ j → s.q^n * r.error V n ≤ K)
    (ht : s.t ≤ k) (hk : k ≤ j) : |r.coeff V k| ≤ s.A*K+s.start := by
  have hq := s.q_pos
  have hb := hK.le
  have hc := hh.telescope hk (show 0 ≤ K/s.q^k by positivity)
    (fun n hn hl => (he n hn (hl.trans hk)).trans_eq (mul_div_cancel₀ K (pow_pos hq _).ne').symm)
    (le_refl s.t) ht
  have hd : s.A * s.q^(k-s.t) * (K / s.q^k) ≤ s.A*K :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.extra.le (Nat.sub_le k s.t))
        s.A_pos.le) (by positivity : 0 ≤ K / s.q^k)).trans_eq
        (by rw [mul_assoc, mul_div_cancel₀ _ (pow_pos hq _).ne'])
  refine le_trans ?_ (add_le_add (hc.trans hd) (hh.initial (ht.trans hk) hv))
  simpa only [sub_zero] using abs_sub_le (r.coeff V k) (r.coeff V s.t) 0

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
