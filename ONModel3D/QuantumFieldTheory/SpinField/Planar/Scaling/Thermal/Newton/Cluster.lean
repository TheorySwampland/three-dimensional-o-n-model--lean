module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit

/-! The maximal correlation estimate for separated polynomial words
is homogeneous in the field. Its constant is uniform over the rows
of a mass window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation OrderedPhase
open scoped Topology

variable {D : ℝ} {P : FieldLaw 2} {n k : ℕ}

private theorem at_row (b : Band) (j : ℕ) (f : Fin n → SpinTest 2) (g : Fin k → SpinTest 2)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ L)
    (hg : ∀ i y, g i y ≠ 0 → ‖y‖ ≤ L) (x : Point 2) (hx : 8 * (L+3) ≤ ‖x‖) :
    let g' := fun i => spatialShift (-x) (g i)
    |mixedMoment (row b j) (Fin.append f g') - mixedMoment (row b j) f * mixedMoment (row b j) g'| ≤
      600 * (L+3) / ‖x‖ * Real.sqrt (mixedMoment (row b j) (Fin.append f f) *
        mixedMoment (row b j) (Fin.append g' g')) := by
  have hr : 1 ≤ (scale j).val := by
    rw [scale, Decay.Flat.inverseMesh_mesh]
    exact one_le_pow₀ one_le_two
  have h := spatialCluster_at_scale (input b).reflected 0 (scale j) hr f g hL hf hg x hx
  simp only [covariance_fluctuationProduct, integral_fluctuationProduct_sq] at h
  have he : row b j = (XY.freeState b).map (fun σ => multiplier b j • fluctuation 0 (scale j) σ) :=
    rfl
  simp only [he, mixedMoment_smul_fluctuation]
  let s := multiplier b j
  have h₁ (X Y Z : ℝ) : s ^ (n+k) * X - s ^ n * Y * (s ^ k * Z) =
      s ^ (n+k) * (X - Y * Z) := by ring
  have h₂ (X Y : ℝ) : s ^ (n+n) * X * (s ^ (k+k) * Y) =
      (s ^ (n+k)) ^ 2 * (X * Y) := by ring
  rw [h₁, abs_mul, h₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem InWindow.cluster_bound (h : InWindow D P) (f : Fin n → SpinTest 2)
    (g : Fin k → SpinTest 2) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ L)
    (hg : ∀ i y, g i y ≠ 0 → ‖y‖ ≤ L) (x : Point 2) (hx : 8 * (L+3) ≤ ‖x‖) :
    |mixedMoment P (Fin.append f (fun i => spatialShift (-x) (g i))) -
      mixedMoment P f * mixedMoment P g| ≤
      600 * (L+3) / ‖x‖ * Real.sqrt (mixedMoment P (Fin.append f f) *
        mixedMoment P (Fin.append g g)) := by
  obtain ⟨b, u, _, _, hl⟩ := id h
  let g' := fun i => spatialShift (-x) (g i)
  have hs := le_of_tendsto_of_tendsto' (((hl.2 _ (Fin.append f g')).2.2.sub
    ((hl.2 _ f).2.2.mul (hl.2 _ g').2.2)).abs)
    (((hl.2 _ (Fin.append f f)).2.2.mul (hl.2 _ (Fin.append g' g')).2.2).sqrt.const_mul _)
    (fun j => at_row (b j) (u j) f g hL hf hg x hx)
  unfold g' at hs
  rw [spatialShift_append, h.moment_shift (-x) g, h.moment_shift (-x) (Fin.append g g)] at hs
  exact hs

theorem InWindow.cluster (h : InWindow D P) (f : Fin n → SpinTest 2) (g : Fin k → SpinTest 2)
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (hg : ∀ j, HasCompactSupport (⇑(g j))) :
    Tendsto (fun x : Point 2 => mixedMoment P (Fin.append f (fun j => spatialShift (-x) (g j))))
      (cocompact (Point 2)) (𝓝 (mixedMoment P f * mixedMoment P g)) := by
  have hc : IsCompact ((⋃ i, tsupport ⇑(f i)) ∪ (⋃ j, tsupport ⇑(g j))) :=
    (isCompact_iUnion hf).union (isCompact_iUnion hg)
  obtain ⟨L, hL, hb⟩ := hc.isBounded.exists_pos_norm_le
  have hs (i) (y) (hy : f i y ≠ 0) : ‖y‖ ≤ L :=
    hb _ (.inl (Set.mem_iUnion.mpr ⟨i, subset_tsupport _ hy⟩))
  have hs' (i) (y) (hy : g i y ≠ 0) : ‖y‖ ≤ L :=
    hb _ (.inr (Set.mem_iUnion.mpr ⟨i, subset_tsupport _ hy⟩))
  have ht : Tendsto (fun x : Point 2 => ‖x‖) (cocompact (Point 2)) atTop :=
    tendsto_norm_cocompact_atTop
  have hz := (ht.const_div_atTop (600 * (L+3))).mul_const
    (Real.sqrt (mixedMoment P (Fin.append f f) * mixedMoment P (Fin.append g g)))
  rw [zero_mul] at hz
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz)
  filter_upwards [ht.eventually_ge_atTop (8 * (L+3))] with x hx
  rw [Real.norm_eq_abs]
  exact h.cluster_bound f g hL.le hs hs' x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
