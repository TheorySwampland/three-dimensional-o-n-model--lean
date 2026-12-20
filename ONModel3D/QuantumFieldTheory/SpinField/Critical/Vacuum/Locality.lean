module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.ReducedSwap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Exchange

/-! Adapted from OSReconstruction, Chapter VI NativeLocality,
BoundaryValuesComparison and Adapter.Wightman (ModularPhysics
contributors, Apache-2.0). Both boundary distributions are continuous,
so compact exhaustion preserves the mixed exchange identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

private theorem spacelike_bridge {x y : Point 2} (h : Minkowski.Spacelike (x-y)) :
    MinkowskiSpace.AreSpacelikeSeparated 2 x y := by
  have he : Minkowski.square (x-y) = MinkowskiSpace.minkowskiNormSq 2 (x-y) := by
    simp [Minkowski.square,Minkowski.metric,MinkowskiSpace.minkowskiNormSq,
      MinkowskiSpace.minkowskiInner,MinkowskiSpace.metricSignature,Matrix.mulVec,dotProduct,
      Matrix.diagonal_apply,mul_comm]
  rwa [Minkowski.Spacelike,he] at h

theorem Coherent.swap_compact (h : Coherent D) (l : Fin (k+1) → Fin N)
    (i : Fin (k+1)) (hi : i.val + 1 < k+1) (f : Test 2 (k+1)) (hc : HasCompactSupport ⇑f)
    (hs : ∀ x, f x ≠ 0 → Minkowski.Spacelike (x i - x ⟨i.val+1,hi⟩)) :
    D.full (k+1) l f = D.full (k+1) (l ∘ Equiv.swap i ⟨i.val+1,hi⟩)
      (localityPermuteSchwartzCLM (Equiv.swap i ⟨i.val+1,hi⟩) f) := by
  let j : Fin k := ⟨i.val,Nat.lt_of_succ_lt_succ hi⟩
  let φ := diffVarReduction 2 k f
  have hφ : ⇑φ = reducedFiberMarginal (d := 2) k f :=
    (reducedFiberMarginal_eq_diffVarReduction (d := 2) k f).symm
  have hφc : HasCompactSupport ⇑φ := by
    rw [hφ]
    exact reducedFiberIntegral_hasCompactSupport k f hc
  have hφs : Function.support ⇑φ ⊆ reducedSpacelikeSwapEdge (d := 2) k i ⟨i.val+1,hi⟩ := by
    rw [hφ]
    exact reducedFiberIntegral_support_subset_of_absolute_reduced_support k f _
      (fun x hx => reducedDiffMapReal_mem_reducedSpacelikeSwapEdge_of_areSpacelikeSeparated
        k i ⟨i.val+1,hi⟩ x (spacelike_bridge (hs x hx)))
  have he := h.reduced_swap l j φ hφc fun x hx =>
    (mem_reducedSpacelikeSwapEdge_adjacent_iff k i hi x).mp (hφs hx)
  rw [D.full_succ,D.full_succ,localityPermuteSchwartzCLM,diffVarReduction_absPerm_eq]
  exact he.symm

theorem Coherent.locality (h : Coherent D) : Locality D.full := by
  intro n l i hi f g j hs hswap
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let σ := Equiv.swap i j
    let U := {x : Config 2 (k+1) | Minkowski.Spacelike (x i - x j)}
    have hz : ∀ x ∉ U, f x = 0 := fun x hx => by
      by_contra hfx
      exact hx (hs x hfx)
    obtain ⟨φ,hc,hzero,ht⟩ := exists_compactSupportApprox_zeroOff_npoint (d := 2) U f hz
    let P := localityPermuteSchwartzCLM (d := 2) σ
    have he : g = P f := SchwartzMap.ext hswap
    rw [he]
    have heq (r : ℕ) : D.full (k+1) l (φ r) = D.full (k+1) (l ∘ σ) (P (φ r)) :=
      h.swap_compact l i hi (φ r) (hc r) fun x hx => by
        by_contra hn
        exact hx (hzero r x hn)
    apply tendsto_nhds_unique (((D.full (k+1) l).continuous.tendsto f).comp ht)
    apply ((((D.full (k+1) (l ∘ σ)).comp P).continuous.tendsto f).comp ht).congr'
    exact Eventually.of_forall fun r => (heq r).symm

theorem locality_of_ordered {M : MomentFamily N} (hos : IsOSMultiplet M)
    (he : D.OrderedRecovery M) : Locality D.full :=
  (coherent_of_ordered hos he).locality

theorem locality_of_wick {M : MomentFamily N} (hos : IsOSMultiplet M)
    (hw : IsJointWickPair M D.full) : Locality D.full :=
  locality_of_ordered hos (D.ordered_of_wick hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
