module

public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Flow
import ONModel3D.StatisticalMechanics.Cylinder.Selected.Gaussian
import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Arc
import Mathlib.Tactic

/-! Gaussian domination applied to the periodic flows. There is no
restriction on the homogeneous field or the real moment parameter. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset MeasureTheory PhaseDiagram
open High (Torus)
open Selected (Size)

variable {N L a b d : ℕ+} {P : ℕ} {β B n : ℝ}

private theorem moment (hβ : 0 < β) (hs : Size P L a b d) (S : Finset (Torus a b d))
    {g : Torus a b d × Fin 3 → ℝ} (hg : (∑ e, g e ^ 2) ≤ B)
    (he : ∀ F : Torus a b d → ℝ,
      (∑ e, g e * (F e.1 - F (FixedCenter.Large.target (High.box a b d) e))) =
        (∑ y ∈ S, F y) - n * ((∑ y, F y) / Fintype.card (Torus a b d)))
    (h : ℝ) (c : Fin N) (t : ℝ) :
    (∫ σ, Real.exp (t * ((∑ i ∈ S, (σ i).val c) - n * torusMean σ c))
      ∂Ghost.law N β (High.box a b d) h) ≤ Real.exp (t^2 * B / (2*β)) := by
  have hh := Selected.gaussian hβ hs.ea hs.eb hs.ed (0 : Fin N) h c (fun e => t * g e)
  have ht (σ : Torus a b d → Spin N) :
      (∑ e, t * g e * ((σ e.1).val c -
        (σ (FixedCenter.Large.target (High.box a b d) e)).val c)) =
      t * ((∑ i ∈ S, (σ i).val c) - n * torusMean σ c) := by
    simp only [mul_assoc,← mul_sum]
    rw [he (fun i => (σ i).val c),torusMean,PiLp.smul_apply,smul_eq_mul,
      Concentration.coord_sum,div_eq_inv_mul]
  simp only [ht,mul_pow,← mul_sum] at hh
  exact hh.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _)) (by positivity)))

theorem bounds (N : ℕ+) (hβ : 0 < β) (P : ℕ) : ∃ C > (0:ℝ), Bounds N β P C := by
  obtain ⟨C,hC,h⟩ := flow P
  refine ⟨C / (2*β),by positivity,?_⟩
  intro L a b d hs r U hU hi hr x H c t S
  obtain ⟨g,hg,he⟩ := h hs hU hi hr x
  exact (moment hβ hs S hg he H c t).trans_eq (by congr 1; ring)

theorem local_bound (N : ℕ+) (hβ : 0 < β) (P : ℕ) : ∃ C > (0:ℝ), Local N β P C := by
  obtain ⟨C,hC,h⟩ := cube P
  refine ⟨C / (2*β),by positivity,?_⟩
  intro L a b d hs n hn hL H c t
  obtain ⟨g,hg,he⟩ := h hs hn hL
  exact (moment hβ hs _ hg he H c t).trans_eq (by congr 1; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
