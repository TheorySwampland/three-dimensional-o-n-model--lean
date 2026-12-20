module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GapOrder
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionRow

/-! Real mixed words with a uniform gap in a single coordinate,
os/time.md (2). Every slot participates in the logarithmic row bound,
including the part of the word to the right of the insertion chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

variable {N : ℕ+} {μ : FieldLaw N} {i : Fin N} {A t ε : ℝ} {m : ℕ}

theorem WindowEstimate.gap_row (hw : WindowEstimate μ i A) (hA : 0 ≤ A)
    (ht : 0 < t) {f : Fin (2*m) → RealTest} {x : Config 2 (2*m)} (u : Fin 3)
    (hε : ε ≤ t/8) (hf : ∀ j, IsUnitBumpAt (f j) (x j) ε)
    (hx : ∀ a b, a ≠ b → t ≤ |x a u - x b u|) (a : Fin (2*m)) :
    (∑ b ∈ Finset.univ.erase a, windowPair μ i (f a) (f b)) ≤
      3 * (1+12*A) * (1+t⁻¹ ^ 3) * Real.log (Real.exp 1 + m) := by
  obtain ⟨e,he⟩ := gap_order_bumps u ht hε hf hx
  obtain ⟨B,_,hBt,hrow⟩ := NonzeroQFT.insertion_row_sum_add_one_le hA
    (by positivity : 0 < 3/4 * t)
  have hb : B ≤ 3 * (1+12*A) * (1+t⁻¹ ^ 3) := by
    have hl : 1 + (3/4*t)⁻¹ ^ 3 ≤ 3 * (1+t⁻¹ ^ 3) := by
      rw [mul_inv]
      nlinarith only [show 0 ≤ t⁻¹ ^ 3 by positivity]
    exact hBt.trans ((mul_le_mul_of_nonneg_left hl (by positivity :
      0 ≤ 1+12*A)).trans_eq (by ring))
  have hlog : 0 ≤ Real.log (Real.exp 1 + m) :=
    Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨j,rfl⟩ := e.surjective a
  have hr := hrow m (fun a b => windowPair μ i (f (e a)) (f (e b))) j (by
    intro k hkj
    have hne : (k.val:ℝ) ≠ j.val := by
      exact_mod_cast (show k.val ≠ j.val from fun h => hkj (Fin.ext h))
    exact hw _ _ (hf _).nonneg (hf _).nonneg (hf _).mass (hf _).mass _
      (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hne))) (he j k hkj.symm))
  have hs : (∑ b ∈ Finset.univ.erase (e j), windowPair μ i (f (e j)) (f b)) =
      ∑ b ∈ Finset.univ.erase j, windowPair μ i (f (e j)) (f (e b)) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),Finset.sum_erase_eq_sub (Finset.mem_univ _),
      ← Equiv.sum_comp e (fun b => windowPair μ i (f (e j)) (f b))]
  exact hs.le.trans ((le_add_of_nonneg_left zero_le_one).trans
    (hr.trans (mul_le_mul_of_nonneg_right hb hlog)))

theorem JointChargeMoments.gap (h : JointChargeMoments μ i) (hw : WindowEstimate μ i A)
    (hA : 0 ≤ A) : JointGapBound μ := by
  have hC : 1 ≤ 3 * (1+12*A) := by linarith
  refine ⟨Real.exp 2 * (3 * (1+12*A)),
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hC,?_⟩
  intro t ht m l f x u ε hε hf hx
  let D := 3 * (1+12*A) * (1+t⁻¹ ^ 3) * Real.log (Real.exp 1 + m)
  have hlog : 1 ≤ Real.log (Real.exp 1 + m) :=
    (Real.log_exp 1).ge.trans
      (Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (Nat.cast_nonneg m)))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (by positivity))) hlog
  let K (a b : Fin (2*m)) := windowPair μ i (f a) (f b)
  have hrow (a : Fin (2*m)) (_ : a ∈ Finset.univ) : ∑ b ∈ Finset.univ.erase a, K a b ≤ D :=
    hw.gap_row hA ht u hε hf hx a
  have he := exp_offDiagonal_chain (R := Finset.univ) (m := m) (k := 0)
    (by simp) (by simp) hD (L := 0) le_rfl hrow (by simp)
  refine (h _ l f f (chainWeight Finset.univ m D)
    (fun a => (hf a).hasCompactSupport) (fun a y => (abs_of_nonneg ((hf a).nonneg y)).le)
    (chainWeight_pos _ _ hD)).trans (he.trans_eq ?_)
  simp only [mul_zero,Real.exp_zero,pow_zero,one_mul,D,mul_assoc]

theorem JointChargeMoments.gap_of_limit {ν : ProbabilityMeasure (SpinConfiguration N)}
    {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {F : Spacing → SpinConfiguration N → Field N}
    {a : ℕ → Spacing} (h : JointChargeMoments μ i)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    JointGapBound μ :=
  h.gap (windowEstimate_of_limit hr hs hF ha hl i) gridDecayConstant_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
