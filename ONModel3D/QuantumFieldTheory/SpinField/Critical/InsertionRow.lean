module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChainWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionInput
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! Row sums of the covariance between separated windows. Only the
off-diagonal estimate is used, and all rows use the same field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt insertionRowCenter insertionRow_gap_le_dist insertionRow_natDist_eq_abs_sub)

variable {N : ℕ+} {μ : FieldLaw N} {i : Fin N} {A : ℝ}

def WindowEstimate (μ : FieldLaw N) (i : Fin N) (A : ℝ) : Prop :=
  ∀ (f g : RealTest), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    (∫ x, f x) = 1 → (∫ x, g x) = 1 →
    ∀ r : ℝ, 0 < r → (∀ x y, f x ≠ 0 → g y ≠ 0 → r ≤ dist x y) →
      windowPair μ i f g ≤ A * (r⁻¹ ^ 3 + r⁻¹)

theorem windowEstimate_of_limit {ν : ProbabilityMeasure (SpinConfiguration N)}
    {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {F : Spacing → SpinConfiguration N → Field N}
    {a : ℕ → Spacing} (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin N) : WindowEstimate μ i gridDecayConstant := by
  intro f g hf hp hfm hgm r hr' hsep
  simpa only [hfm,hgm,mul_one] using windowPair_le hr hs hF ha hl i hf hp hr' hsep

/-- The coefficient bound with one independent positive scalar per
slot. No diagonal entries of the covariance matrix occur. -/
def JointChargeMoments (μ : FieldLaw N) (i : Fin N) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (l : I → Fin N) (f F : I → RealTest) (d : I → ℝ),
    (∀ j, HasCompactSupport ⇑(F j)) → (∀ j x, |f j x| ≤ F j x) → (∀ j, 0 < d j) →
    |∫ ω, ∏ j, ω (componentTest (l j) (f j)) ∂μ.toMeasure| ≤
      Real.exp (offDiagonal d (fun j k => windowPair μ i (F j) (F k))) / ∏ j, d j

theorem JointChargeMoments.separated (h : JointChargeMoments μ i) (hw : WindowEstimate μ i A) :
    JointSeparatedBound μ := by
  intro n r hr
  let L := A * (r⁻¹ ^ 3 + r⁻¹)
  refine ⟨Real.exp ((n:ℝ) * (((n-1:ℕ):ℝ)*L)),Real.exp_pos _,?_⟩
  intro l F hc hp hm hsep
  have hle := h _ l F F (fun _ => 1) hc
    (fun j x => (abs_of_nonneg (hp j x)).le) (fun _ => zero_lt_one)
  rw [Finset.prod_const_one,div_one] at hle
  refine hle.trans (Real.exp_le_exp.mpr ?_)
  have hb (j k : Fin n) (hjk : j ≠ k) : windowPair μ i (F j) (F k) ≤ L :=
    hw _ _ (hp j) (hp k) (hm j) (hm k) r hr (hsep j k hjk)
  simpa only [Fintype.card_fin] using
    (offDiagonal_one (K := fun j k => windowPair μ i (F j) (F k)) hb)

theorem WindowEstimate.row (hw : WindowEstimate μ i A) (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 1 ≤ B ∧ B ≤ 3 * (1 + 12*A) * (1 + t⁻¹ ^ 3) ∧
      ∀ (m : ℕ) (o v : Point 2), ‖v‖ = 1 → ∀ ε : ℝ, ε ≤ t/8 →
      ∀ F : Fin (2*m) → RealTest,
        (∀ j, IsUnitBumpAt (F j) (insertionRowCenter o v t j) ε) →
        ∀ j, (∑ k ∈ Finset.univ.erase j, windowPair μ i (F j) (F k)) ≤
          B * Real.log (Real.exp 1 + m) := by
  obtain ⟨B,hB,hBt,hrow⟩ := NonzeroQFT.insertion_row_sum_add_one_le hA
    (by positivity : 0 < 3/4 * t)
  refine ⟨B,hB,hBt.trans ?_,?_⟩
  · have hl : 1 + (3/4*t)⁻¹ ^ 3 ≤ 3 * (1 + t⁻¹ ^ 3) := by
      rw [mul_inv]
      nlinarith only [show 0 ≤ t⁻¹ ^ 3 by positivity]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+12*A)).trans_eq (by ring)
  intro m o v hv ε hε F hf j
  refine (le_add_of_nonneg_left zero_le_one).trans
    (hrow m (fun j k => windowPair μ i (F j) (F k)) j ?_)
  intro k hkj
  have hgap := Nat.dist_pos_of_ne (fun he : j.val = k.val => hkj (Fin.ext he.symm))
  rw [← insertionRow_natDist_eq_abs_sub]
  refine hw _ _ (hf j).nonneg (hf k).nonneg (hf j).mass (hf k).mass _
    (by positivity) ?_
  intro x y hx hy
  exact insertionRow_gap_le_dist o v hv ht.le hε (Ne.symm hkj)
    (Metric.mem_closedBall.mp ((hf j).support hx)) (Metric.mem_closedBall.mp ((hf k).support hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
