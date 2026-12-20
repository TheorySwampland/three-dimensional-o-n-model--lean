module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionRow

/-! Labelled insertion estimates, os/angular.md (2), (4) ⇒ (5).
The weight for each slot is chosen after fixing the chain and the
endpoint set. All constants precede the quantifier over chain length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {μ : FieldLaw N} {i : Fin N} {A : ℝ}

theorem JointChargeMoments.chain (h : JointChargeMoments μ i)
    (hw : WindowEstimate μ i A) (hA : 0 ≤ A) : JointInsertionChainBound μ := by
  let L (r : ℝ) := A * (r⁻¹ ^ 3 + r⁻¹)
  let D (k : ℕ) (r : ℝ) := Real.exp ((8 * (k:ℝ) + 4 * (k:ℝ)^2) * L r)
  refine ⟨Real.exp 2 * (3 * (1 + 12*A)),D,by positivity,fun _ _ => Real.exp_pos _,?_⟩
  intro t ht
  obtain ⟨B,hB,hBt,hrow⟩ := hw.row hA ht
  refine ⟨Real.exp 2 * B,
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hB,?_,?_⟩
  · rw [mul_assoc (Real.exp 2)]
    exact mul_le_mul_of_nonneg_left hBt (Real.exp_pos _).le
  intro m k r hr l f F chain o v ε hv hε hc hs hf hm hsep
  let I := Fin (m+k) × Fin 2
  let R : Finset I := Finset.univ.image chain
  let K (j z : I) := windowPair μ i (F j) (F z)
  let U := B * Real.log (Real.exp 1 + m)
  have hU : 1 ≤ U := by
    refine one_le_mul_of_one_le_of_one_le hB ?_
    exact (Real.log_exp 1).ge.trans
      (Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (Nat.cast_nonneg m)))
  have hR : R.card = 2*m := by
    unfold R
    rw [Finset.card_image_of_injective _ chain.injective,Finset.card_univ,Fintype.card_fin]
  have hE : Rᶜ.card = 2*k := by
    rw [Finset.card_compl,hR]
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    omega
  have hinner (j : I) (hj : j ∈ R) : ∑ z ∈ R.erase j, K j z ≤ U := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hj
    unfold R
    rw [← Finset.image_erase chain.injective,Finset.sum_image chain.injective.injOn]
    exact hrow m o v hv ε hε (F ∘ chain) hc s
  have hp (j : I) (x) : 0 ≤ F j x := (abs_nonneg _).trans (hf j x)
  have hend (j z : I) (hjz : j ≠ z) (hj : j ∉ R) : K j z ≤ L r := by
    have hj' : j ∉ Set.range chain := by
      rintro ⟨s,rfl⟩
      exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    exact hw _ _ (hp j) (hp z) (hm j) (hm z) r hr (hsep j hj' z (Ne.symm hjz))
  have houter (j z : I) (hjz : j ≠ z) (he : j ∉ R ∨ z ∉ R) : K j z ≤ L r := by
    rcases he with hj | hz
    · exact hend j z hjz hj
    · exact (windowPair_comm μ i (F j) (F z)).le.trans (hend z j (Ne.symm hjz) hz)
  have hL : 0 ≤ L r := by unfold L; positivity
  refine (h I l f F (chainWeight R m U) hs hf (chainWeight_pos R m hU)).trans ?_
  refine (exp_offDiagonal_chain hR hE hU hL hinner houter).trans_eq ?_
  rw [mul_assoc (Real.exp 2) B]

/-- Only the off-diagonal moment estimate remains once the mesh
limit is supplied. The two conclusions use exactly this law. -/
theorem JointChargeMoments.insertion {ν : ProbabilityMeasure (SpinConfiguration N)}
    {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {F : Spacing → SpinConfiguration N → Field N}
    {a : ℕ → Spacing} (h : JointChargeMoments μ i)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    JointSeparatedBound μ ∧ JointInsertionChainBound μ := by
  have hw := windowEstimate_of_limit hr hs hF ha hl i
  exact ⟨h.separated hw,h.chain hw gridDecayConstant_pos.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
