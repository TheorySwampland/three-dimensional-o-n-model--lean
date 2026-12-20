module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Section

/-! Adapted from OSReconstruction, Chapter VI ForwardTubeEuclideanGrowth
(ModularPhysics contributors, Apache-2.0). The collision-controlled
ordering and the spectral tube estimate give a common weighted
bound for all internal words at each fixed arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

theorem coincidence_nonempty (k : ℕ) [NeZero k] : (CoincidenceLocus 2 (k+1)).Nonempty := by
  have hne : (0 : Fin (k+1)) ≠ Fin.last k := by
    intro h
    exact NeZero.ne k (by simpa using (congrArg Fin.val h).symm)
  exact ⟨0,0,Fin.last k,hne,rfl⟩

theorem Coherent.weighted (h : Coherent D) (k : ℕ) [NeZero k] :
    ∃ (C : ℝ) (p r : ℕ), 0 < C ∧ ∀ (l : Fin (k+1) → Fin N) (x : Config 2 (k+1)),
      ‖realSection D l x‖ * Metric.infDist x (CoincidenceLocus 2 (k+1)) ^ (r+1) ≤
        C * (1 + ‖x‖) ^ p := by
  obtain ⟨C,p,r,hC,hbound⟩ := flatWick_bound D k
  obtain ⟨c,hc,horder⟩ := exists_osiiCollisionControlledOrder 2 k
  let B := 2 + (c/4)⁻¹
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C * 6 ^ p * B ^ r * 2,p+r+1,r,by positivity,fun l x => ?_⟩
  by_cases hx : x ∈ CoincidenceLocus 2 (k+1)
  · rw [realSection_zero D l hx,norm_zero,zero_mul]
    positivity
  obtain ⟨R,σ,hR,hdet,hpos,hnorm,hwall⟩ := horder x hx
  let i : OSIIEuclideanOrderIndex 2 k := (⟨R,hR,hdet⟩,σ)
  let q : Config 2 k := BHW.reducedDiffMapReal (k+1) 2 (osiiEuclideanOrderAction i x)
  let δ := Metric.infDist x (CoincidenceLocus 2 (k+1))
  have hδ : 0 < δ :=
    (isClosed_CoincidenceLocus.notMem_iff_infDist_pos (coincidence_nonempty k)).mp hx
  have hne : (0 : Fin (k+1)) ≠ Fin.last k := by
    intro he
    exact NeZero.ne k (by simpa using (congrArg Fin.val he).symm)
  have hδmax : δ ≤ 2 * ‖x‖ :=
    (infDist_CoincidenceLocus_le_pairDifference x 0 (Fin.last k) hne).trans
      ((norm_sub_le _ _).trans (by
        linarith [norm_le_pi_norm x 0,norm_le_pi_norm x (Fin.last k)]))
  have hw : c/4 * δ ≤ wall q := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hwall (by norm_num)).trans (timeGap_le_wall q hpos)
  have hwpos : 0 < wall q := (mul_pos (by positivity) hδ).trans_le hw
  have hdiv : δ / wall q ≤ (c/4)⁻¹ := by
    rw [inv_eq_one_div,div_le_div_iff₀ hwpos (by positivity)]
    simpa only [one_mul,mul_comm] using hw
  have hs : δ * (1 + (wall q)⁻¹) ≤ B * (1 + ‖x‖) := by
    have he : δ * (1 + (wall q)⁻¹) = δ + δ / wall q := by
      rw [div_eq_mul_inv]
      ring
    rw [he]
    dsimp [B]
    nlinarith [mul_nonneg (inv_nonneg.mpr (show 0 ≤ c/4 by positivity)) (norm_nonneg x)]
  have hq : 1 + ‖q‖ ≤ 6 * (1 + ‖x‖) := by
    have hn : ‖q‖ ≤ 6 * ‖x‖ := by
      norm_num at hnorm
      exact hnorm
    linarith
  rw [h.realSection_eqOn l i hpos]
  change ‖(D.data k (l ∘ σ)).kernel (fun j => wickRotatePoint (q j))‖ * δ ^ (r+1) ≤ _
  calc
    _ ≤ (C * (1 + ‖q‖) ^ p * (1 + (wall q)⁻¹) ^ r) * δ ^ (r+1) :=
      mul_le_mul_of_nonneg_right (hbound (l ∘ σ) q hpos) (by positivity)
    _ = C * (1 + ‖q‖) ^ p * (δ * (1 + (wall q)⁻¹)) ^ r * δ := by
      rw [mul_pow,pow_succ]
      ring
    _ ≤ C * (6 * (1 + ‖x‖)) ^ p * (B * (1 + ‖x‖)) ^ r * (2 * (1 + ‖x‖)) := by
      gcongr
      linarith
    _ = C * 6 ^ p * B ^ r * 2 * (1 + ‖x‖) ^ (p+r+1) := by
      simp only [mul_pow,pow_add,pow_one]
      ring

theorem Coherent.weightedKernel (h : Coherent D) [NeZero k] (l : Fin (k+1) → Fin N) :
    Nonempty (ACROneEuclideanWeightedKernelData (d := 2) (analyticKernel D l)) := by
  obtain ⟨C,p,r,hC,hb⟩ := h.weighted k
  exact ⟨{ C_bd := C
           N := p
           q := r
           C_bd_pos := hC
           measurable := (h.realSection_measurable l).aestronglyMeasurable
           weighted_bound := Eventually.of_forall (hb l) }⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
