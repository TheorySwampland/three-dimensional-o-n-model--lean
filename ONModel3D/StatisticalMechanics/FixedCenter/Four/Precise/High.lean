module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Budget

/-! Uniform high-frequency bound at any block size at most the inverse scale.
See center/adaptive.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings local_difference continuous_difference)

def highConstant (C : ℝ) := 512 * (C + 4) * (physicalCost + 2)

theorem highConstant_pos {C : ℝ} (hC : 0 < C) : 0 < highConstant C := by
  have := physicalCost_pos
  unfold highConstant
  positivity

theorem frequency_bound {X Z t : ℝ} (hX : 0 < X) (hZ : Z ≤ X ^ 2) (ht : 0 < t)
    (ht' : t ≤ X⁻¹) : t ^ 2 * Real.sqrt (Z + (8 * t)⁻¹ ^ 2) ≤ 2 / X := by
  have h₁ : t * X ≤ 1 := by rwa [← le_div_iff₀ hX, one_div]
  have h₂ : t ^ 2 * Z ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_pos ht hX).le h₁ 2
    rw [mul_pow, one_pow] at hh
    exact (mul_le_mul_of_nonneg_left hZ (sq_nonneg t)).trans hh
  have h₃ : t ^ 2 * (8 * t)⁻¹ ^ 2 = 1 / 64 := by
    field_simp
    norm_num
  have h₄ : t * Real.sqrt (Z + (8 * t)⁻¹ ^ 2) ≤ 2 := by
    conv_lhs => lhs; rw [← Real.sqrt_sq ht.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    have he : t ^ 2 * (Z + (8 * t)⁻¹ ^ 2) ≤ 4 := by rw [mul_add]; linarith
    exact (Real.sqrt_le_sqrt he).trans_eq (by norm_num : Real.sqrt 4 = 2)
  rw [sq, mul_assoc]
  exact (mul_le_mul ht' h₄ (by positivity) (by positivity)).trans_eq (by ring)

variable {N : ℕ+} {a b : Fin N} {k R : ℕ} {hab : a ≠ b} {β s h v C K X : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R} {κ : Type} [Fintype κ]
  {D : Channel (DyadicTorus k → Spin N) κ}

theorem Model.high (m : Model hab β s h P j v C) (hl : Level hab β s h P j v K)
    (q : Budget (priorLaw β a b k s h) (readings hab) D)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) (hX : 0 < X) (hz : v + q.strength ≤ X ^ 2)
    {n : ℕ} (hn : 0 < n) (hn' : (n : ℝ) ≤ X⁻¹) :
    full hab (continuous_dyadicAction β a b k s h) P j D (local_difference F n) ≤
      highConstant C * (v + q.strength) * K / X := by
  have hc := m.regular.continuous F hF
  have hC := m.constant
  have hH := continuous_dyadicAction β a b k s h
  let M := priorLaw β a b k s h
  let l := (8 * (n : ℝ))⁻¹
  have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have ha (t : Spin N) : |l * F t| ≤ 1 / 2 := by
    have ht : 0 < l := by unfold l; positivity
    have hv : l ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    rw [abs_mul, abs_of_pos ht]
    have := mul_le_mul hv (m.regular.bound F hF t) (abs_nonneg _) (by norm_num)
    linarith
  let B := group M (continuous_signal hc) (fun _ _ => ha _)
  let U := D.tensor (B.rebase M)
  let L := 256 * (C + 4) * (n : ℝ) ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  have hf (x : DyadicTorus k) := continuous_difference hc n x
  have h₁ := m.coins.scaled_mono hH
    (fun ω => tame_sum Finset.univ fun x => terminal_gain_tame hab hH P j D (hf x) ω)
    (fun ω => (terminal_entropy_tame hab hH P j U ω).const_mul L)
    (fun ω σ => high_test m.regular m.constant hF hn (l := l) rfl ha D (terminal hab hH P j ω σ))
  rw [full_eq hab hH P j D hf, scaled_mul] at h₁
  refine h₁.trans (le_trans
    (mul_le_mul_of_nonneg_left (m.combined hl q hF ha) hL) ?_)
  have hp := physicalCost_pos
  have hk := hl.pos
  have hv := m.pos
  have hq := q.strength_nonneg
  have hh := frequency_bound hX hz (by positivity : 0 < (n : ℝ)) hn'
  have hh' := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 256 * (C + 4) * (physicalCost + 2) * (v + q.strength) * K)
  unfold highConstant
  dsimp only [L, l]
  convert hh' using 1 <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
