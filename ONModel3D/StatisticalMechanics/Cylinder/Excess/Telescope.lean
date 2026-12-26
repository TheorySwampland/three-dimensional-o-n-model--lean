module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Seam
import Mathlib.Tactic

/-! Iterate the one-doubling estimate to bound the difference from the common infimum
over even widths. Only separated-width monotonicity is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

def jump (N L : ℕ+) (β : ℝ) :=
  Real.log (Spectral.partition N (2*L) β (2*L).val) -
    8 * Real.log (Spectral.partition N L β L.val)

def adjust (N L : ℕ+) (β ε : ℝ) := pressure N L β - ε / (L.val:ℝ)^2

theorem adjust_diff (N L : ℕ+) (β ε : ℝ) :
    adjust N (2*L) β ε - adjust N L β ε =
      (jump N L β / L.val + 6*ε) / (8 * (L.val:ℝ)^2) := by
  have hp := Shape.width_pos L
  unfold adjust pressure jump
  rw [twice_val]
  field_simp
  ring

theorem chain (h : ∀ R : ℕ+, L ≤ R → Even R.val → adjust N R β ε ≤ adjust N (2*R) β ε)
    (hL : Even L.val) (n : ℕ) :
    L ≤ 2^n*L ∧ Even ((2^n*L : ℕ+).val) ∧ adjust N L β ε ≤ adjust N (2^n*L) β ε := by
  induction n with
  | zero => simpa only [pow_zero, one_mul, le_refl, true_and, and_true] using hL
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine ⟨ih.1.trans ?_, ?_, ih.2.2.trans (h _ ih.1 ih.2.1)⟩
    · exact le_mul_of_one_le_left' (by decide)
    · simp only [PNat.mul_coe, PNat.val_ofNat]
      exact even_two_mul _

theorem all_lower (hβ : 0 ≤ β) (hε : 0 < ε)
    (h : ∀ R : ℕ+, L ≤ R → Even R.val → adjust N R β ε ≤ adjust N (2*R) β ε)
    (hL : Even L.val) (hR : Even R.val) :
    adjust N L β ε ≤ pressure N R β := by
  let n := 2*R.val
  obtain ⟨-,he,ha⟩ := chain h hL n
  have hr : 2*R.val ≤ ((2^n*L : ℕ+).val) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    exact (Nat.lt_two_pow_self : n < 2^n).le.trans (Nat.le_mul_of_pos_right _ L.pos)
  exact ha.trans ((sub_le_self _ (by positivity : 0 ≤ ε / (((2^n * L : ℕ+).val : ℝ)^2))).trans
    (pressure_le N hβ hR he hr))

theorem eventual_chain
    (h : Tendsto (fun L => jump N L β / L.val) Shape.widths (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ R : ℕ+, L ≤ R → Even R.val →
      adjust N R β ε ≤ adjust N (2*R) β ε := by
  have he : ∀ᶠ R : ℕ+ in Shape.widths, adjust N R β ε ≤ adjust N (2*R) β ε := by
    filter_upwards [h.eventually (le_mem_nhds (by linarith : -(6*ε) < 0))] with R hR
    rw [← sub_nonneg, adjust_diff]
    exact div_nonneg (neg_le_iff_add_nonneg.mp hR) (by positivity)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (Shape.eventually_width.mp he)
  exact ((eventually_ge_atTop r).filter_mono Shape.widths_le).mono
    fun _ hL R hR => hr R (hL.trans hR)

theorem sandwich (hβ : 0 ≤ β)
    (h : Tendsto (fun L => jump N L β / L.val) Shape.widths (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, bulk N β ≤ pressure N L β ∧ adjust N L β ε ≤ bulk N β := by
  filter_upwards [Shape.even, eventual_chain h hε] with L hL hc
  let S := {p : ℝ | ∃ R : ℕ+, Even R.val ∧ p = pressure N R β}
  have hm : pressure N L β ∈ S := ⟨L, hL, rfl⟩
  have hl : adjust N L β ε ∈ lowerBounds S := by
    rintro p ⟨R,hR,rfl⟩
    exact all_lower hβ hε hc hL hR
  exact ⟨csInf_le ⟨_,hl⟩ hm, le_csInf ⟨_,hm⟩ hl⟩

theorem input_of_jump (hβ : 0 ≤ β)
    (h : Tendsto (fun L => jump N L β / L.val) Shape.widths (𝓝 0)) :
    Skew.Input N β (bulk N β) := by
  have hb : ∀ᶠ L : ℕ+ in Shape.widths, (L.val:ℝ)^3 * bulk N β ≤
      Real.log (Spectral.partition N L β L.val) := by
    filter_upwards [sandwich hβ h zero_lt_one] with L hL
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hL.1
  refine ⟨hb, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hb, sandwich hβ h (half_pos hε)] with L hl hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl) (by positivity))]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hp := Shape.width_pos L
  have hh := hu.2
  unfold adjust pressure at hh
  rw [div_le_iff₀ hp]
  field_simp at hh
  linarith only [hh]

theorem pressure_limit (h : Skew.Input N β (bulk N β)) :
    Tendsto (fun L => pressure N L β) Shape.widths (𝓝 (bulk N β)) := by
  have ht := h.2.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp Skew.width_limit)
  rw [← zero_add (bulk N β)]
  refine (ht.add_const _).congr fun L => ?_
  have hp := Shape.width_pos L
  simp only [Function.comp_apply, pressure]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
