module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Spectator

/-! Labelled adaptation of OSReconstruction, Chapter VI NativeLocality
(ModularPhysics contributors, Apache-2.0). An adjacent swap fixes the
spectator height, changes the real reduced coordinates and exchanges
two internal labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

theorem Coherent.reduced_perm (h : Coherent D) (l : Fin (k+1) → Fin N)
    (σ : Equiv.Perm (Fin (k+1))) (z : ComplexConfig 2 k) :
    analyticKernel D (l ∘ σ) (BHW.reducedDiffSection (k+1) 2
      (BHW.permOnReducedDiff (n := k+1) (d := 2) σ z)) =
      analyticKernel D l (BHW.reducedDiffSection (k+1) 2 z) := by
  rw [BHW.permOnReducedDiff_apply,BHW.reducedDiffSection_reducedDiffMap_eq_sub_basepoint]
  let x := BHW.reducedDiffSection (k+1) 2 z
  exact (h.analytic_translate (l ∘ σ) (fun a => x (σ a)) (-x (σ 0))).trans
    (h.analytic_perm l σ x)

theorem Coherent.shifted_perm (h : Coherent D) (l : Fin (k+1) → Fin N)
    (σ : Equiv.Perm (Fin (k+1))) (y : Config 2 k)
    (hy : realPermOnReducedDiff (d := 2) k σ y = y) (u : ℝ) (x : Config 2 k) :
    shiftedKernel D (l ∘ σ) y u (realPermOnReducedDiff k σ x) =
      shiftedKernel D l y u x := by
  let z := fun i μ => (x i μ : ℂ) + (u : ℂ) * (y i μ : ℂ) * Complex.I
  have hz : z = (fun i μ => (x i μ : ℂ)) +
      ((u : ℂ) * Complex.I) • (fun i μ => (y i μ : ℂ)) := by
    ext i μ
    simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hperm : BHW.permOnReducedDiff (n := k+1) (d := 2) σ z =
      fun i μ => (realPermOnReducedDiff (d := 2) k σ x i μ : ℂ) +
        (u : ℂ) * (y i μ : ℂ) * Complex.I := by
    rw [hz,map_add,map_smul]
    ext i μ
    have hx := congrFun (congrFun (ofReal_realPermOnReducedDiff_eq k σ x) i) μ
    have hy' := congrFun (congrFun (ofReal_realPermOnReducedDiff_eq k σ y) i) μ
    rw [hy] at hy'
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (congrArg₂ (fun a b : ℂ => a + ((u : ℂ) * Complex.I) * b) hx.symm hy'.symm).trans
      (by ring)
  have hp := h.reduced_perm l σ z
  rw [hperm] at hp
  exact hp

theorem Coherent.spectator_swap (h : Coherent D) (l : Fin (k+1) → Fin N) (j : Fin k)
    (φ : Test 2 k) (hc : HasCompactSupport ⇑φ)
    (hs : ∀ x ∈ tsupport ⇑φ, MinkowskiSpace.IsSpacelike 2 (x j)) {u : ℝ} (hu : 0 < u) :
    spectator D (l ∘ Equiv.swap j.castSucc j.succ) j u
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realPermOnReducedDiffCLE (d := 2) k (Equiv.swap j.castSucc j.succ)) φ) =
      spectator D l j u φ := by
  have hj : j.castSucc.val + 1 < k + 1 := Nat.succ_lt_succ j.isLt
  let σ := Equiv.swap j.castSucc j.succ
  let e := realPermOnReducedDiffCLE (d := 2) k σ
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have hψc : HasCompactSupport ⇑ψ := hc.comp_homeomorph e.toHomeomorph
  have hψs : ∀ x ∈ tsupport ⇑ψ, MinkowskiSpace.IsSpacelike 2 (x j) := by
    intro x hx
    have hs' := hs (e x) (tsupport_comp_subset_preimage ⇑φ e.continuous hx)
    have he : e x j = -x j := realPermOnReducedDiff_adjacentSwap_selected k j.castSucc hj x
    rw [he] at hs'
    exact (OSReconstruction.minkowski_isSpacelike_neg_iff (x j)).mp hs'
  let y := osiiAdjacentSpectatorHeight (d := 2) j
  have hfix : realPermOnReducedDiff k σ y = y :=
    realPermOnReducedDiff_adjacent_eq_self_of_gap_zero j _ (by simp [y,osiiAdjacentSpectatorHeight])
  have hF (x : Config 2 k) : shiftedKernel D l y u (e x) = shiftedKernel D (l ∘ σ) y u x := by
    have he : (l ∘ σ) ∘ σ = l := by
      funext a
      simp [σ]
    have h' := h.shifted_perm (l ∘ σ) σ y hfix u x
    rw [he] at h'
    exact h'
  change spectator D (l ∘ σ) j u ψ = spectator D l j u φ
  rw [h.spectator_integral _ j ψ hψc hψs hu,h.spectator_integral _ j φ hc hs hu]
  calc
    _ = ∫ x, shiftedKernel D l y u (e x) * φ (e x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hF]
      rfl
    _ = _ := MeasurePreserving.integral_comp
      (realPermOnReducedDiff_adjacentSwap_measurePreserving (d := 2) k j.castSucc hj)
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x => shiftedKernel D l y u x * φ x)

theorem Coherent.reduced_swap_tsupport (h : Coherent D) (l : Fin (k+1) → Fin N) (j : Fin k)
    (φ : Test 2 k) (hc : HasCompactSupport ⇑φ)
    (hs : ∀ x ∈ tsupport ⇑φ, MinkowskiSpace.IsSpacelike 2 (x j)) :
    (D k (l ∘ Equiv.swap j.castSucc j.succ)).boundaryDistribution
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realPermOnReducedDiffCLE (d := 2) k (Equiv.swap j.castSucc j.succ)) φ) =
      (D k l).boundaryDistribution φ := by
  apply tendsto_nhds_unique (spectator_tendsto D _ j _)
  apply (spectator_tendsto D l j φ).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (h.spectator_swap l j φ hc hs hu).symm

theorem Coherent.reduced_swap (h : Coherent D) (l : Fin (k+1) → Fin N) (j : Fin k)
    (φ : Test 2 k) (hc : HasCompactSupport ⇑φ)
    (hs : ∀ x ∈ Function.support ⇑φ, MinkowskiSpace.IsSpacelike 2 (x j)) :
    (D k (l ∘ Equiv.swap j.castSucc j.succ)).boundaryDistribution
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (realPermOnReducedDiffCLE (d := 2) k (Equiv.swap j.castSucc j.succ)) φ) =
      (D k l).boundaryDistribution φ := by
  have hj : j.castSucc.val + 1 < k + 1 := Nat.succ_lt_succ j.isLt
  have hedge : Function.support ⇑φ ⊆ reducedSpacelikeSwapEdge (d := 2) k j.castSucc j.succ :=
    fun x hx => (mem_reducedSpacelikeSwapEdge_adjacent_iff k j.castSucc hj x).mpr (hs x hx)
  obtain ⟨f,hc',hs',ht⟩ :=
    reducedSpacelikeSwapEdge_strictTSupport_exhaustion_of_publicSupport j.castSucc hj φ hc hedge
  let σ := Equiv.swap j.castSucc j.succ
  let P : Test 2 k →L[ℂ] Test 2 k :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realPermOnReducedDiffCLE (d := 2) k σ)
  have he (n : ℕ) : (D k (l ∘ σ)).boundaryDistribution (P (f n)) =
      (D k l).boundaryDistribution (f n) :=
    h.reduced_swap_tsupport l j (f n) (hc' n) fun x hx =>
      (mem_reducedSpacelikeSwapEdge_adjacent_iff k j.castSucc hj x).mp (hs' n hx)
  apply tendsto_nhds_unique ((((D k (l ∘ σ)).boundaryDistribution.comp P).continuous.tendsto φ).comp ht)
  apply (((D k l).boundaryDistribution.continuous.tendsto φ).comp ht).congr'
  exact Eventually.of_forall fun n => (he n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
