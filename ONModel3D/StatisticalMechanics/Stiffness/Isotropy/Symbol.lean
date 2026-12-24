module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol
public import MaximalCorrelation.Definition

/-! Signed permutations of the lattice sites act on symbols by the same
signed permutations of the momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward

theorem isOpen_punctured : IsOpen (interior zone \ {0} : Set Momentum) :=
  isOpen_interior.sdiff isClosed_singleton

/-- A signed permutation of the momentum components. -/
def turnMap (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (k : Momentum) : Momentum :=
  fun i => ε i * k (π i)

variable {K : Site → ℝ} {d : Momentum} {F : Momentum → ℂ}
  {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)

theorem continuous_turnMap : Continuous (turnMap π ε) := by
  unfold turnMap
  fun_prop

include hε in
theorem preserving_turnMap : MeasurePreserving (turnMap π ε) volume volume := by
  have hs (i : Fin 3) : MeasurePreserving (fun t : ℝ => ε i * t) := by
    rcases hε i with h | h
    · rw [show (fun t : ℝ => ε i * t) = id by funext t; simp [h]]
      exact MeasurePreserving.id _
    · simpa only [h, neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
  exact (volume_preserving_pi hs).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) π).symm

include hε in
theorem injective_turnMap : Function.Injective (turnMap π ε) := by
  intro k l h
  funext i
  have := congrFun h (π.symm i)
  have h₀ : ε (π.symm i) ≠ 0 := by rcases hε (π.symm i) with h | h <;> rw [h] <;> norm_num
  simpa only [turnMap, Equiv.apply_symm_apply, mul_right_inj' h₀] using this

include hε in
theorem abs_turnMap (k : Momentum) (i : Fin 3) : |turnMap π ε k i| = |k (π i)| := by
  rw [turnMap, abs_mul]
  rcases hε i with h | h <;> simp [h]

theorem mem_zone_iff {k : Momentum} : k ∈ zone ↔ ∀ i, |k i| ≤ Real.pi :=
  ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (abs_le.mp (h i)).1,
    fun i => (abs_le.mp (h i)).2⟩⟩

theorem mem_interior_iff {k : Momentum} : k ∈ interior zone ↔ ∀ i, |k i| < Real.pi := by
  change k ∈ interior (cube 3) ↔ _
  rw [interior_cube]
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, abs_lt]

include hε in
theorem turnMap_mem_punctured {k : Momentum} (hk : k ∈ interior zone \ {0}) :
    turnMap π ε k ∈ interior zone \ {0} := by
  refine ⟨mem_interior_iff.mpr fun i => ?_, fun h => hk.2 ?_⟩
  · rw [abs_turnMap hε]
    exact mem_interior_iff.mp hk.1 _
  · refine injective_turnMap hε (h.trans ?_)
    funext i
    simp [turnMap]

include hε in
/-- The zone and its volume are invariant under signed permutations. -/
theorem integral_turn (G : Momentum → ℂ) :
    (∫ k in zone, G (turnMap π ε k)) = ∫ k in zone, G k := by
  have hz : turnMap π ε ⁻¹' zone = zone := by
    ext k
    simp only [Set.mem_preimage, mem_zone_iff, abs_turnMap hε]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h _⟩
  have := (preserving_turnMap (π := π) hε).setIntegral_preimage_emb
    ((continuous_turnMap (π := π) (ε := ε)).measurableEmbedding (injective_turnMap hε)) G zone
  rwa [hz] at this

include hε in
theorem symbol_turn (hF : HasSymbol K d F) {e : Fin 3 → ℤ} (he : ∀ i, (e i : ℝ) = ε i) (a : Site)
    (c : Momentum) (hc : ∀ i, ε i * c (π i) = (a i : ℝ) + d i) :
    HasSymbol (fun x => K (QFTInfra.LatticeMaximalCorrelation.signedPermutation π e x + a)) c
      (fun k => F (turnMap π ε k)) := by
  have hp := preserving_turnMap (π := π) hε
  have hb := (continuous_turnMap (π := π) (ε := ε)).measurableEmbedding (injective_turnMap hε)
  have hz : turnMap π ε ⁻¹' zone = zone := by
    ext k
    simp only [Set.mem_preimage, mem_zone_iff, abs_turnMap hε]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h _⟩
  refine ⟨?_, hF.2.1.comp continuous_turnMap.continuousOn fun k hk => turnMap_mem_punctured hε hk,
    fun x => ?_⟩
  · have := (hp.integrableOn_comp_preimage hb (f := F) (s := zone)).mpr hF.1
    rwa [hz] at this
  · rw [hF.2.2, ← integral_turn (π := π) hε]
    congr 1
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only
    congr 3
    have hs : ∑ i, k i * ((x i : ℝ) + c i) = ∑ i, k (π i) * ((x (π i) : ℝ) + c (π i)) :=
      (Equiv.sum_comp π fun i => k i * ((x i : ℝ) + c i)).symm
    rw [hs]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have h₁ : ε i * ε i = 1 := by rcases hε i with h | h <;> rw [h] <;> norm_num
    simp only [turnMap, QFTInfra.LatticeMaximalCorrelation.signedPermutation, Pi.add_apply]
    push_cast
    rw [he]
    linear_combination (-(ε i * k (π i))) * hc i + k (π i) * ((x (π i) : ℝ) + c (π i)) * h₁

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
