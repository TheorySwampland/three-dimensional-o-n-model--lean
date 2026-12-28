module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# The marked component contributes only its wall prediction

Replace the marked source by its strict-interior Gibbs average. Both
the separate product tests and the arbitrary joint test are unchanged
by this replacement inside the original finite free graph.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint


open Critical NonGaussian Construction Construction.WallGate

variable {Ω P : Finset Site} {X Y : Observable} {s : ℕ}

/-- Internal resampling with a spectator outside the updated region. -/
theorem resample_free (h : neighborhood (box (s - 1)) ⊆ Ω)
    (hf : Continuous X) (hy : Continuous Y) (hs : DependsOn Y (P : Set Site))
    (hd : Disjoint P (box (s - 1))) :
    (∫ σ, gibbsAverage (box (s - 1)) X σ * Y σ
        ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) =
      ∫ σ, X σ * Y σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure := by
  let B := box (s - 1)
  let F : C(SpinConfiguration 2, ℝ) := ⟨_, hf.fun_mul hy⟩
  have he (σ : SpinConfiguration 2) (η : Pattern 2 B) : Y (fillRegion B σ η) = Y σ := by
    apply hs
    intro x hx
    simp only [fillRegion, dite_eq_right (show x ∉ B from Finset.disjoint_left.mp hd hx)]
  refine Eq.trans ?_ (integral_resample_of_interior betaChi h 0 (exterior 0) F).symm
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage B X σ * Y σ = resample betaChi B F σ
  simp only [gibbsAverage_finite hf.measurable, resample, F, ContinuousMap.coe_mk,
    ← integral_patternLaw, he, integral_mul_const]

namespace Layout

variable {K : Type} [Fintype K] {A : ℝ} {D S T O : K → Finset Site}
    (L : Layout betaChi A Ω (box (4 * s)) (box s) (cubeWall (4 * s)) D S T)
    (g : Passage Ω D S T O)

include L

omit [Fintype K] in
theorem interior (hs : 0 < s) : neighborhood (box (s - 1)) ⊆ Ω :=
  (freeCube_interior hs (Nat.sub_le s 1)).trans (L.family.contains none)

theorem remote : Disjoint (unionOf S) (box (s - 1)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨k, hk⟩ := mem_unionOf.mp hx
  exact Finset.disjoint_left.mp (L.family.separated (show some k ≠ none by simp))
    ((L.branch k).outer hk) (Cut.box_subset (show s - 1 ≤ 4 * s by omega) hy)

theorem updated_products (hs : 0 < s) (hf : Continuous X)
    {d : ℝ} (ht : Products betaChi Ω S X d) :
    Products betaChi Ω S (gibbsAverage (box (s - 1)) X) d := by
  intro f hc hu hb
  have hp : DependsOn (fun σ => ∏ k, f k σ) (unionOf S : Set Site) :=
    fun ⦃_ _⦄ he => Finset.prod_congr rfl fun k _ =>
      hu k fun _ hi => he _ (mem_unionOf.mpr ⟨k, hi⟩)
  rw [resample_free (L.interior hs) hf (continuous_finsetProd _ fun k _ => hc k)
    hp L.remote]
  exact ht f hc hu hb

include g in
theorem wall (hs : 0 < s) {d : ℝ} (hd : 0 ≤ d)
    (hf : Continuous X) (hX : DependsOn X (box (s - 1) : Set Site))
    (hh : Continuous Y) (hu : DependsOn Y (unionOf S : Set Site)) (hb : ∀ σ, |Y σ| ≤ 1)
    (ht : Products betaChi Ω S X d) :
    (∫ σ, X σ * Y σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure)^2 ≤
      d * (A ^ 2) ^ Fintype.card K * (A ^ Fintype.card (Option K) * prediction X s) := by
  have h₀ : (0 : Site) ∈ Ω :=
    L.family.contains none (show (0 : Site) ∈ box (4 * s) from mem_box_norm.mpr (by simp))
  have hw : DependsOn (gibbsAverage (box (s - 1)) X) (box s : Set Site) := by
    have hh := hX.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le s 1)))
    exact (wall_dependsOn hs hf.measurable hh).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [← resample_free (L.interior hs) hf hh hu L.remote, prediction_wall hf.measurable]
  exact L.square NonGaussian.Threshold.betaChi_pos.le ⟨0, h₀⟩ g hd
    (continuous_gibbsAverage (.of_continuous hf) hX) hw hh hu hb (L.updated_products hs hf ht)

end Layout

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
