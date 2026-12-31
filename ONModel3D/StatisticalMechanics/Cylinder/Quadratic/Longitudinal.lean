module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Chernoff
import ONModel3D.StatisticalMechanics.Cylinder.Selected.Axis
import Mathlib.Tactic

/-! The field pays for selection of the zero mode. The centered block
has a Gaussian bound, with variance parameter of order the fifth power
of the side. Both errors are exponentially small in the side. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open Filter MeasureTheory PhaseDiagram
open High (Torus)
open Typical (cube)
open Selected (Size)

variable {N L a b d : ℕ+} {β h K ε : ℝ} {P n : ℕ}

theorem width (h : (n:ℝ) ≤ Real.sqrt L.val) : n ≤ L.val :=
  Nat.cast_le.mp (h.trans (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast L.pos))))

theorem combine {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E U V : Set X} {A B c d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : E ⊆ U ∪ V) (hu : μ.real U ≤ A * Real.exp (-c * n))
    (hv : μ.real V ≤ B * Real.exp (-d * n)) :
    μ.real E ≤ (A+B) * Real.exp (-(min c d) * n) := by
  rw [add_mul]
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add hu hv).trans (add_le_add ?_ ?_)))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))) hA
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))) hB

private theorem centered_tail (hK : 0 < K) (hg : Spread.Local N β P K) (hs : Size P L a b d)
    (hn : 1 ≤ n) (hw : n ≤ L.val) (h : ℝ) (he : 0 < ε) :
    (Ghost.law N β (High.box a b d) h).real
      {σ | ε * (n:ℝ)^3 ≤ -((∑ i ∈ (cube n).image (High.box a b d), (σ i).val 0) -
        (n:ℝ)^3 * torusMean σ 0)} ≤ Real.exp (-(ε^2 / (4*K)) * n) := by
  let B := (cube n).image (High.box a b d)
  let f (σ : PeriodicConfig N (Torus a b d)) :=
    (∑ i ∈ B, (σ i).val 0) - (n:ℝ)^3 * torusMean σ 0
  have hc : Continuous f := (continuous_finsetSum B fun i _ =>
    (spinCoordinate N 0).continuous.comp (continuous_apply i)).sub
    (((EuclideanSpace.proj (0 : Fin N) : SpinSpace N →L[ℝ] ℝ).continuous.comp
      (continuous_torusMean N _)).const_mul _)
  have hv : 0 < K * (n:ℝ)^5 := by positivity
  refine (Concentration.one_sided (f := fun σ => -f σ) hc.neg hv ?_
    (by positivity : 0 ≤ ε * (n:ℝ)^3)).trans_eq ?_
  · intro t
    simpa only [f, B, mul_neg, neg_mul, neg_sq, mul_right_comm K (t^2)] using
      hg hs hn hw h 0 (-t)
  · congr 1
    field_simp

theorem longitudinal_of_local (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hK : 0 < K) (hg : Spread.Local N β P K) :
    Longitudinal N β P := by
  intro ε he
  obtain ⟨C,c,hC,hc,hs⟩ := Selected.longitudinal hN hβ hm P (half_pos he)
  refine ⟨C+1,min c ((ε/2)^2 / (4*K)),1,by positivity,by positivity,one_pos,?_⟩
  filter_upwards [hs] with L hL a b d hr h hh _ n hn hw hV
  have hu := (hL a b d hr h hh).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hV (neg_nonpos.mpr hc.le))) hC.le)
  have hv := centered_tail hK hg hr hn (width hw) h (half_pos he)
  refine combine hC.le zero_le_one ?_ hu (hv.trans_eq (one_mul _).symm)
  intro σ hσ
  refine or_iff_not_imp_left.mpr fun hx => ?_
  change ¬ torusMean σ 0 ≤ spontaneousMagnetization N β - ε/2 at hx
  simp only [Set.mem_ofPred_eq] at hσ ⊢
  linarith only [hσ, mul_le_mul_of_nonneg_left (le_of_not_ge hx)
    (by positivity : 0 ≤ (n:ℝ)^3)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
