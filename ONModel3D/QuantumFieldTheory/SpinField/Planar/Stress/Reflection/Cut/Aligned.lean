module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Aligned
import all ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# A cube with aligned boundary spins

Pinning the one-site outer layer in the angle representation implements
the aligned Gibbs law on the strict interior. Factors supported only on
the pins cancel in the normalized law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {Ω D T S : Finset Site} {β : ℝ}

private theorem factor (β : ℝ) (h : Disjoint T D) (hi : neighborhood D ⊆ T ∪ D) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ η : Pattern 2 D,
      ONModel3D.weight β (T ∪ D) 0 (joinPattern h (fun _ => XY.axis) η) =
        ONModel3D.weight β D (fun x => (XY.aligned x).val) η * c := by
  have he : fillRegion T XY.aligned (fun _ => XY.axis) = XY.aligned := by
    funext x
    simp [fillRegion, XY.aligned]
  obtain ⟨c, hc⟩ := factor_weight β h 0 XY.aligned
    (fun _ hx hn => (hn (hi hx)).elim) (fun _ => XY.axis)
  rw [he] at hc
  refine ⟨c, ?_, hc⟩
  intro hz
  have h' := hc (fun _ => XY.axis)
  rw [hz, mul_zero] at h'
  exact (Real.exp_pos _).ne' h'

private theorem fix_outer (h : Disjoint T D) (η : Pattern 2 (T ∪ D)) :
    fixAngles (region (T ∪ D) T) 1 (XY.points _ η) =
      XY.points _ (joinPattern h (fun _ => XY.axis)
        (Finset.restrict₂ (π := fun _ => Spin 2) Finset.subset_union_right η)) := by
  funext i
  obtain ⟨x, hx⟩ := i
  change (if _ then (1 : Circle) else XY.point (η ⟨x, hx⟩)) = XY.point (joinPattern _ _ _ ⟨x, hx⟩)
  rcases Finset.mem_union.mp hx with ht | hd
  · rw [ite_eq_left (mem_region.mpr ht), join_left h _ _ ht hx, XY.point_axis]
  · rw [ite_eq_right (mt mem_region.mp (Finset.disjoint_left.mp h.symm hd)), join_right h _ _ hd hx]
    rfl

private theorem test_outer (h : Disjoint T D) {F : Observable} (hf : DependsOn F (D : Set Site))
    (η : Pattern 2 D) :
    sample (T ∪ D) F (XY.points _ (joinPattern h (fun _ => XY.axis) η)) =
      F (fillRegion D XY.aligned η) := by
  rw [sample, Homeomorph.symm_apply_apply]
  apply hf
  intro x hx
  have hu := Finset.mem_union_right T (show x ∈ D from hx)
  rw [fillRegion, fillRegion, dite_eq_left hu, dite_eq_left (show x ∈ D from hx),
    join_right h _ _ hx hu]

private theorem induced_full (β : ℝ) (o : ↥Ω) (η : Pattern 2 Ω) :
    induced β o Ω (XY.points _ η) = ONModel3D.weight β Ω 0 η :=
  induced_weight β o (Finset.Subset.refl Ω) η

theorem conditional_plus (β : ℝ) (h : Disjoint T D) (hi : neighborhood D ⊆ T ∪ D)
    (o : ↥(T ∪ D)) {F : Observable} (hc : Continuous F) (hf : DependsOn F (D : Set Site)) :
    conditional (region (T ∪ D) T) (induced β o (T ∪ D)) (sample (T ∪ D) F) 1 =
      ∫ σ, F σ ∂(XY.plusLaw β D).toMeasure := by
  obtain ⟨c, hne, hw⟩ := factor β h hi
  have he (G : (↥(T ∪ D) → Circle) → ℝ) :=
    (XY.points_preserving ↥(T ∪ D)).integral_comp (XY.points ↥(T ∪ D)).measurableEmbedding G
  have hw' := continuous_weight (N := 2) β D (fun x => (XY.aligned x).val)
  have hi' : Continuous fun η =>
      F (fillRegion D XY.aligned η) * ONModel3D.weight β D (fun x => (XY.aligned x).val) η :=
    (hc.comp (continuous_fill D XY.aligned)).mul hw'
  change _ = ∫ σ, (⟨F, hc⟩ : C(SpinConfiguration 2, ℝ)) σ ∂(XY.plusLaw β D).toMeasure
  rw [XY.plusLaw, updateLaw, integral_volumeLaw, finiteExpectation, conditional,
    pinned, pinned, ← he _, ← he _]
  simp only [fix_outer h, test_outer h hf, induced_full, hw, ← mul_assoc,
    integral_mul_const, mul_div_mul_right _ _ hne]
  exact congrArg₂ (· / ·) (XY.integral_restrict_reference Finset.subset_union_right hi')
    (XY.integral_restrict_reference Finset.subset_union_right hw')

theorem aligned_comparison {C : ℝ} (hβ : 0 ≤ β) (o : ↥Ω) (hΩ : Ω = T ∪ D)
    (hs : S ⊆ D) (hd : Disjoint T D) (hi : neighborhood D ⊆ Ω)
    (hc : Cost β Ω S T C) (hC : 0 < C)
    {F : Observable} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hl : DependsOn F (S : Set Site)) :
    (∫ σ, F σ ∂(XY.plusLaw β D).toMeasure) ≤
      C * ∫ σ, F σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure := by
  subst Ω
  have ht := hs.trans (Finset.subset_union_right (s₁ := T))
  rw [← conditional_plus β hd hi o hf (hl.mono (Finset.coe_subset.mpr hs)),
    ← average_induced β o (Finset.Subset.refl _) hf (hl.mono (Finset.coe_subset.mpr ht))]
  exact conditional_upper (region_disjoint (hd.symm.mono_left hs))
    (XY.freeCoupling_nonneg hβ _ _) hC.le (hc.pinBound o (Finset.Subset.refl _))
    (continuous_sample hf) (fun _ => hp _) (sample_depends ht hl)

theorem cube_aligned {C : ℝ} {r : ℕ} {X : Observable}
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hC : 0 < C) (hr : 0 < r) (hX : Continuous X) (hdep : DependsOn X (box r : Set Site)) :
    (∫ σ, |X σ| ∂(XY.plusLaw betaChi (box (4 * r - 1))).toMeasure) ≤
      C * ∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  refine aligned_comparison NonGaussian.Threshold.betaChi_pos.le ⟨0, origin_mem _⟩ ?_
    (Critical.Cut.box_subset (by omega)) ?_ ?_ hc hC hX.abs (fun _ => abs_nonneg _)
    (fun _ _ he => congrArg abs (hdep he))
  · exact (Finset.sdiff_union_of_subset (Critical.Cut.box_subset (Nat.sub_le _ _))).symm
  · exact Finset.disjoint_left.mpr fun _ ht hi => (Finset.mem_sdiff.mp ht).2 hi
  · exact (Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
