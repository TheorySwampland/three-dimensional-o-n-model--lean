module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.History
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Selection and normalization of a large record of the weighted errors.
The bounds given to the compactness step involve only the original two
observables, their coefficients, and the history of the normalized difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

namespace Rate

variable (s : Rate)

def allowance := (1 + s.start + s.A) / s.c
def growth := (1 + s.A) * s.C

theorem allowance_pos : 0 < s.allowance := by
  have := s.start_pos
  have := s.A_pos
  exact div_pos (by positivity) s.lower

theorem growth_pos : 0 < s.growth :=
  mul_pos (add_pos one_pos s.A_pos) s.upper

end Rate

namespace Row

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : Row E} {s : Rate} {J k : ℕ} {V : E}

/-- A signed combination satisfying the starting and dyadic estimates in
the finite-moment transfer, in units `(B*q)^(k-l)`. -/
structure Controlled (r : Row E) (s : Rate) (V W : E) (k : ℕ) : Prop where
  source : ∃ a b : ℝ, W = a • V - b • r.U ∧
    |a| + |b| ≤ s.allowance * (s.B*s.q)^k
  bound : ∀ l, s.t ≤ l → l ≤ k → ‖r.P l W‖ ≤ s.growth * (s.B*s.q)^(k-l)

theorem History.source (h : r.History s J) (ht : s.t ≤ k) (hk : k ≤ J)
    (hv : ‖V‖ ≤ s.M) (hr : r.Record s V k) (hone : 1 ≤ s.q^k * r.error V k) :
    1 + |r.coeff V k| ≤ s.allowance * (s.B*s.q)^k * (r.D k * r.error V k) := by
  have he := r.error_nonneg V k
  have hc := h.telescope hk he hr (le_refl s.t) ht
  have h₀ := h.initial (ht.trans hk) hv
  have ha := s.A_pos
  have hb := s.start_pos
  have hq := s.q_pos
  have hc' : |r.coeff V k| ≤ s.A * s.q^k * r.error V k + s.start := by
    have h₁ := pow_le_pow_right₀ s.extra.le (Nat.sub_le k s.t)
    have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ha.le) he)
    refine le_trans ?_ (add_le_add (hc.trans h₂) h₀)
    simpa only [sub_zero] using abs_sub_le (r.coeff V k) (r.coeff V s.t) 0
  calc
    _ ≤ 1 + (s.A * s.q^k * r.error V k + s.start) := by gcongr
    _ ≤ (1 + s.start + s.A) * (s.q^k * r.error V k) := by
      linarith only [mul_le_mul_of_nonneg_left hone (show 0 ≤ 1+s.start by positivity)]
    _ = s.allowance * s.c * (s.q^k * r.error V k) := by
      rw [Rate.allowance, div_mul_cancel₀ _ s.lower.ne']
    _ ≤ s.allowance * (s.B^k * r.D k) * (s.q^k * r.error V k) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h k ht hk).1 s.allowance_pos.le) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem History.controlled (h : r.History s J) (ht : s.t ≤ k) (hk : k ≤ J)
    (hv : ‖V‖ ≤ s.M) (hr : r.Record s V k) (hone : 1 ≤ s.q^k * r.error V k) :
    r.Controlled s V (r.scaled V k) k := by
  have hd := h.positive ht hk
  have he := pos_of_mul_pos_right (zero_lt_one.trans_le hone) (pow_pos s.q_pos _).le
  constructor
  · let a := (r.D k * r.error V k)⁻¹
    refine ⟨a, a * r.coeff V k, ?_, ?_⟩
    · rw [scaled,residual,smul_sub,smul_smul]
    rw [abs_mul, abs_of_pos (show 0 < a from inv_pos.mpr (mul_pos hd he)),
      ← mul_one_add]
    exact (inv_mul_le_iff₀ (mul_pos hd he)).mpr
      (by rw [mul_comm (r.D k * _)]; exact h.source ht hk hv hr hone)
  intro l hl hlk
  have ha := s.A_pos
  have hq := s.q_pos
  refine (h.record_projection hk hr he hl hlk).trans ?_
  have hrat := (div_le_iff₀ hd).mpr ((h k ht hk).2 l hl hlk)
  refine (mul_le_mul_of_nonneg_left hrat
    (by positivity : 0 ≤ (1+s.A)*s.q^(k-l))).trans_eq ?_
  rw [Rate.growth,mul_pow]
  ring

/-- The record scale can be forced to exceed a given index using only
the global second moment of the original test. -/
theorem History.select (h : r.History s J) (ht : s.t ≤ k) (hk : k ≤ J)
    (hv : ‖V‖ ≤ s.M) (n : ℕ)
    (hlarge : max 1 ((s.B*s.q)^n * (2*s.M) / s.c) < s.q^k * r.error V k) :
    ∃ j, s.t ≤ j ∧ j ≤ k ∧ n ≤ j ∧ r.Record s V j ∧ 1 ≤ s.q^j * r.error V j := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.Icc s.t k)
    (fun j => s.q^j * r.error V j) ⟨k,Finset.mem_Icc.mpr ⟨ht,le_rfl⟩⟩
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have ha := hlarge.trans_le (hm k (Finset.mem_Icc.mpr ⟨ht,le_rfl⟩))
  refine ⟨j,hl,hu,?_,fun l h₁ h₂ => hm l (Finset.mem_Icc.mpr ⟨h₁,h₂.trans hu⟩),
    (le_max_left ..).trans ha.le⟩
  refine le_of_not_gt fun hn => (not_le_of_gt ((le_max_right ..).trans_lt ha)) ?_
  have he := r.error_nonneg V j
  have hq := s.q_pos
  have hb := s.B_pos
  have hs := (h j hl (hu.trans hk)).1
  apply (le_div_iff₀ s.lower).mpr
  calc
    _ ≤ s.q^j * r.error V j * (s.B^j * r.D j) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (s.B*s.q)^j * (r.D j * r.error V j) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      s.base.le s.extra.le) hn.le) ((r.crude V (h.positive hl (hu.trans hk))).trans
        (mul_le_mul_of_nonneg_left hv zero_le_two))
          (mul_nonneg (norm_nonneg _) he) (by positivity)

end Row

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
