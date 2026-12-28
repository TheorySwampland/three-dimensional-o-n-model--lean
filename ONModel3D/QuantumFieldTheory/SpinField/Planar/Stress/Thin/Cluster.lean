module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cluster.Truncation

/-! Clustering of mixed moments for a scalar law obtained from shrinking pin blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical OrderedPhase Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : FieldLaw 1}
  {s q : ℕ → ℕ}

/-- The cluster property needed by the scalar Wick recursion. Only the
finite-dimensional weak limit is used from the convergence assumptions. -/
theorem Limit.cluster (h : Limit ν s q P) (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ k, 1 ≤ s k) (hq : Tendsto q atTop atTop)
    {n m : ℕ} (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ j, HasCompactSupport ⇑(g j)) :
    Tendsto (fun u : Point 2 => mixedMoment P
      (Fin.append f (fun j => spatialShift (-u) (g j)))) (cocompact (Point 2))
      (𝓝 (mixedMoment P f * mixedMoment P g)) := by
  have hc : IsCompact ((⋃ i, tsupport ⇑(f i)) ∪ (⋃ j, tsupport ⇑(g j))) :=
    (isCompact_iUnion hf).union (isCompact_iUnion hg)
  obtain ⟨L, hL, hb⟩ := hc.isBounded.exists_pos_norm_le
  have h₁ (i) (x) (hx : f i x ≠ 0) : ‖x‖ ≤ L :=
    hb _ (.inl (Set.mem_iUnion.mpr ⟨i, subset_tsupport _ hx⟩))
  have h₂ (j) (x) (hx : g j x ≠ 0) : ‖x‖ ≤ L :=
    hb _ (.inr (Set.mem_iUnion.mpr ⟨j, subset_tsupport _ hx⟩))
  have ht : Tendsto (fun u : Point 2 => ‖u‖) (cocompact (Point 2)) atTop :=
    tendsto_norm_cocompact_atTop
  have hz := (ht.const_div_atTop (600 * (L + 1 + 3))).mul_const
    (Real.sqrt (mixedMoment P (Fin.append f f) * mixedMoment P (Fin.append g g)))
  rw [zero_mul] at hz
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz)
  filter_upwards [ht.eventually_ge_atTop (8 * (L + 1 + 3))] with u hu
  rw [Real.norm_eq_abs]
  exact Cluster.mixed_bound h hν hs hq f g hL.le h₁ h₂ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
