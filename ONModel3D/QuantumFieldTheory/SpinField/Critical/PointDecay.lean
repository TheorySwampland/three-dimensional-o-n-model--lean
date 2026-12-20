module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SpinPath
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox

/-! Pointwise control by susceptibility, os/envelope.md (1).
The induction hypothesis is used on both reflected sites at radius
⌊l/8⌋. Taking the small box radius ⌊l/10⁶⌋ keeps the difference
error below half of the desired bound, including the singleton case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b p l : ℕ} {M : ℝ} {x : Site}

theorem spinTwoPoint_average (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hm : 0 ≤ M)
    (hM : ∀ y : Site, (b:ℝ) ≤ dist y 0 → spinTwoPoint ν y ≤ M)
    (hx : 4 * (b:ℝ) + 10 * (p:ℝ) ≤ dist x 0) :
    spinTwoPoint ν x ≤ 8 * susceptibility ν (2*p) / ((p:ℝ)+1)^3 +
      5 * (p:ℝ) * (M / ((b:ℝ)+1)) := by
  let E := 5 * (p:ℝ) * (M / ((b:ℝ)+1))
  have hw (w : Site) (h : w ∈ box p) : spinTwoPoint ν x - E ≤ spinTwoPoint ν (x+w) := by
    have hd := box_dist_le h
    have hi := spinTwoPoint_displacement (x := x) (w := w) hr hs hg hm hM (by linarith)
    have he : 5 * dist w 0 * (M / ((b:ℝ)+1)) ≤ E := by unfold E; gcongr
    linarith only [(abs_le.mp (hi.trans he)).1]
  have h := (Finset.sum_le_sum hw).trans (shifted_box_le hr.stationary hg p x)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at h
  have hc : ((p:ℝ)+1)^3 ≤ ((box p).card:ℝ) := by exact_mod_cast succ_cube_le_card_box p
  rw [← sub_le_iff_le_add]
  exact ((le_div_iff₀ (lt_of_lt_of_le (by positivity) hc)).mpr h).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (susceptibility_pos hg _).le)
      (by positivity) hc)

def pointDecayConstant : ℝ := 16 * 1000000^3

theorem pointDecayConstant_pos : 0 < pointDecayConstant := by
  unfold pointDecayConstant
  positivity

private theorem average_term (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hl : 0 < l)
    (hp : p = l / 1000000) :
    8 * susceptibility ν (2*p) / ((p:ℝ)+1)^3 ≤
      pointDecayConstant * susceptibility ν l / (l:ℝ)^3 / 2 := by
  have hu : (l:ℝ) ≤ 1000000 * ((p:ℝ)+1) := by
    exact_mod_cast (show l ≤ 1000000 * (p+1) by omega)
  have hx := susceptibility_mono hg (show 2*p ≤ l by omega)
  have hχ := (susceptibility_pos hg l).le
  rw [div_right_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 8 * susceptibility ν l * (1000000 * ((p:ℝ)+1))^3 := by gcongr
    _ = _ := by unfold pointDecayConstant; ring

private theorem error_term (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hl : 16 ≤ l)
    (hb : b = l / 8) (hp : p = l / 1000000) :
    5 * (p:ℝ) * ((pointDecayConstant * susceptibility ν b / (b:ℝ)^3) / ((b:ℝ)+1)) ≤
      pointDecayConstant * susceptibility ν l / (l:ℝ)^3 / 2 := by
  have hb' : 0 < b := by omega
  have hl' : 0 < l := by omega
  have hu : (l:ℝ) ≤ 16 * (b:ℝ) := by exact_mod_cast (show l ≤ 16*b by omega)
  have hv : 5 * (p:ℝ) * 16^3 * 2 ≤ (b:ℝ)+1 := by
    exact_mod_cast (show 5*p*16^3*2 ≤ b+1 by norm_num; omega)
  have he : 5 * (p:ℝ) * (l:ℝ)^3 * 2 ≤ (b:ℝ)^3 * ((b:ℝ)+1) := by
    calc
      _ ≤ 5 * (p:ℝ) * (16*(b:ℝ))^3 * 2 := by gcongr
      _ = (b:ℝ)^3 * (5 * p * 16^3 * 2) := by ring
      _ ≤ _ := by gcongr
  have hx := susceptibility_mono hg (show b ≤ l by omega)
  have hχ := (susceptibility_pos hg l).le
  have hC := pointDecayConstant_pos.le
  rw [div_div,← mul_div_assoc,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_left hx hC) he (by positivity)
    (mul_nonneg hC hχ)]

/-- Arbitrary distance at least the specified radius, with no
pointwise order assumption on spins on the same side of a mirror. -/
theorem spinTwoPoint_decay (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hl : 0 < l) (hx : (l:ℝ) ≤ dist x 0) :
    spinTwoPoint ν x ≤ pointDecayConstant * susceptibility ν l / (l:ℝ)^3 := by
  induction l using Nat.strong_induction_on generalizing x with
  | ind l ih =>
    by_cases h : 16 ≤ l
    · let b := l / 8
      let p := l / 1000000
      have hb : 0 < b := by unfold b; omega
      have hb' : b < l := by unfold b; omega
      have hd : 4 * (b:ℝ) + 10 * (p:ℝ) ≤ dist x 0 := by
        refine le_trans ?_ hx
        exact_mod_cast (show 4*b+10*p ≤ l by unfold b p; omega)
      have hM (y : Site) (hy : (b:ℝ) ≤ dist y 0) := ih b hb' hb hy
      have hm := div_nonneg (mul_nonneg pointDecayConstant_pos.le (susceptibility_pos hg b).le)
        (by positivity : 0 ≤ (b:ℝ)^3)
      refine (spinTwoPoint_average hr hs hg hm hM hd).trans ?_
      exact (add_le_add (average_term hg hl (p := p) rfl)
        (error_term hg h (b := b) (p := p) rfl rfl)).trans_eq (add_halves _)
    · have hn : (l:ℝ) ≤ 16 := by exact_mod_cast (show l ≤ 16 by omega)
      refine ((le_abs_self _).trans (abs_spinTwoPoint_le_one ν x)).trans ?_
      rw [le_div_iff₀ (by positivity),one_mul]
      refine (pow_le_pow_left₀ (by positivity) hn 3).trans ?_
      exact (by norm_num [pointDecayConstant] : (16:ℝ)^3 ≤ pointDecayConstant).trans
        (le_mul_of_one_le_right pointDecayConstant_pos.le (one_le_susceptibility hg l))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
