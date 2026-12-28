module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Negative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter.Density

/-! The window density at an aligned window and an exterior turned by a right
angle is at most the density of the free law. On a finite free graph this is
the orthogonal pinning inequality, with the common rotation removed. The full
state follows by continuity of the window density in the volume law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Twist (quarter)
open Relay (channel turn aligned)
open Filter LayerBridge LayerBridge.Twist
open Stress.Fixed.Construction.WallGate (region mem_region region_disjoint induced)
open scoped Topology

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D Λ : Finset Site}

private theorem window_empty (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (y : Pattern 2 (∅ : Finset Site)) : windowDensity 2 ∅ (β, ν) y = 1 := by
  have h (σ : SpinConfiguration 2) : conditionalDensity β ∅ σ y = 1 := by
    have he : (∫ ξ, weight β ∅ (fun x => (σ x).val) ξ ∂reference 2 ∅) =
        weight β ∅ (fun x => (σ x).val) y := by
      rw [integral_congr_ae (.of_forall fun ξ =>
        congrArg (weight β ∅ fun x => (σ x).val) (Subsingleton.elim ξ y))]
      simp
    rw [conditionalDensity, he]
    exact div_self (Real.exp_pos _).ne'
  rw [windowDensity_apply]
  simp [h]

private theorem neighborhood_mono (h : C ⊆ D) : neighborhood C ⊆ neighborhood D :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono _ (incident_mono h)) (Finset.image_mono _ (incident_mono h)))

/-- Pins at a right angle on a finite free graph. -/
private theorem pinned_le {T : Finset Site} (hβ : 0 ≤ β) (o : ↥Λ)
    (hd : Disjoint (region Λ C) (region Λ T)) :
    given (region Λ C) (region Λ T) (induced β o Λ) (fun _ => quarter⁻¹) 1 ≤
      marginal (region Λ C) (induced β o Λ) (fun _ => quarter⁻¹) := by
  let W := induced β o Λ
  let a : ↥Λ → Circle := fixAngles (region Λ C) (fun _ => quarter⁻¹) 1
  have hc : Continuous W := continuous_graphWeight _ _ _
  have hp (z) : 0 < W z := graphWeight_pos _ _ _ z
  have hJ : 0 ≤ XY.freeCoupling β Λ Λ := fun e => XY.freeCoupling_nonneg hβ _ _ e
  have ho := pinned_opposite (Stress.Fixed.Construction.WallGate.first o)
    (Stress.Fixed.Construction.WallGate.last o) hJ hd ((fun _ => quarter) * a)
    (fun i hi => by simp [a, fixAngles, hi])
    (fun i hi => by simp [a, fixAngles, Finset.disjoint_right.mp hd hi])
  dsimp only at ho
  rw [pinned_graph_const] at ho
  have hr : pinned (region Λ C ∪ region Λ T) W ((fun _ => quarter) * a) =
      pinned (region Λ C ∪ region Λ T) W a := by
    simp only [W, induced, graphWeight_eq]
    exact pinned_mul_const _ _ _ a quarter fun e => div_self' quarter
  have hm : pinned (region Λ C) W (fun _ => quarter⁻¹) = pinned (region Λ C) W 1 :=
    pinned_graph_const _ _ _ _ _
  change pinned (region Λ C ∪ region Λ T) W a / pinned (region Λ T) W 1 ≤
    pinned (region Λ C) W (fun _ => quarter⁻¹) / ∫ z, W z ∂XY.product ↥Λ
  rw [hm, div_le_div_iff₀ (pinned_pos _ hc hp 1) (total_pos hc hp), mul_comm]
  rw [← hr]
  exact ho

private theorem finite {T : Finset Site} (hβ : 0 ≤ β) (hT : Disjoint T D) (h : C ⊆ D)
    (hi : neighborhood D ⊆ T ∪ D) (hC : neighborhood C ⊆ T ∪ D) (o : ↥(T ∪ D)) :
    channel β (XY.freeLaw β (T ∪ D)) D C (turn quarter XY.aligned) (aligned C) ≤ 1 := by
  let u : Spin 2 := XY.point.symm quarter⁻¹
  have hu : XY.point u = quarter⁻¹ := XY.point.apply_symm_apply _
  have he := (Relay.Angle.Invariant.local_free β hC).constant D XY.aligned u
  rw [hu, inv_inv] at he
  rw [← he]
  let η : Pattern 2 (T ∪ D) := fun _ => u
  have hη : XY.points ↥(T ∪ D) η = fun _ => quarter⁻¹ := funext fun _ => hu
  have h₁ := plus_density (β := β) hT hi h o η
  have h₂ := free_density (β := β) hC (h.trans Finset.subset_union_right) o η
  rw [hη] at h₁ h₂
  change windowDensity 2 C (β, XY.plusLaw β D) (fun _ => u) /
    windowDensity 2 C (β, XY.freeLaw β (T ∪ D)) (fun _ => u) ≤ 1
  refine (div_le_one (windowDensity_pos _ _ _)).mpr ?_
  exact h₁.trans_le ((pinned_le hβ o (region_disjoint (hT.symm.mono_left h))).trans_eq h₂.symm)

theorem local_free (hβ : 0 ≤ β) (h : C ⊆ D) (hΛ : neighborhood D ⊆ Λ) :
    channel β (XY.freeLaw β Λ) D C (turn quarter XY.aligned) (aligned C) ≤ 1 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · change windowDensity 2 ∅ (β, updateLaw β D _) _ / windowDensity 2 ∅ (β, _) _ ≤ 1
    rw [window_empty, window_empty, div_one]
  have hD : D ⊆ Λ := (subset_neighborhood D).trans hΛ
  have hu : Λ \ D ∪ D = Λ := Finset.sdiff_union_of_subset hD
  have hf := finite (T := Λ \ D) hβ Finset.sdiff_disjoint h (by rwa [hu])
    (by rw [hu]; exact (neighborhood_mono h).trans hΛ) ⟨x, Finset.mem_union_right _ (h hx)⟩
  rwa [hu] at hf

theorem full (hβ : 0 ≤ β) (h : C ⊆ D) (hμ : IsFreeBoundaryState β μ) :
    channel β μ D C (turn quarter XY.aligned) (aligned C) ≤ 1 := by
  have hs : μ = XY.freeState β := free_unique hμ (XY.freeState_free hβ)
  have ht : Tendsto (fun n => XY.freeLaw β (box n)) atTop (𝓝 μ) := by
    rw [hs]
    exact XY.tendsto_freeLaw hβ eventually_subset_box
  have hw : Tendsto (fun n => windowDensity 2 C (β, XY.freeLaw β (box n)) (aligned C)) atTop
      (𝓝 (windowDensity 2 C (β, μ) (aligned C))) :=
    ((continuous_eval_const (aligned C)).tendsto _).comp
      (((windowDensity 2 C).continuous.tendsto (β, μ)).comp (tendsto_const_nhds.prodMk_nhds ht))
  have hc : Tendsto (fun n => channel β (XY.freeLaw β (box n)) D C (turn quarter XY.aligned)
      (aligned C)) atTop (𝓝 (channel β μ D C (turn quarter XY.aligned) (aligned C))) :=
    tendsto_const_nhds.div hw (windowDensity_pos _ _ _).ne'
  exact le_of_tendsto hc ((eventually_subset_box (neighborhood D)).mono fun n hn =>
    local_free hβ h hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter
end
