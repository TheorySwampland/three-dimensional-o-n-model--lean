module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace

/-! Pinning inside two boxes with disjoint collars factors
over the actual exterior of the two boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open LayerBridge.Surface
open LayerBridge.Exterior (updates_kernel)
open Stress.Fixed.Construction.WallGate (region mem_region region_disjoint induced sample
  continuous_sample sample_depends average_induced)
open NonGaussian (betaChi)
open Quarter (observe_depends)
open Relay

variable {S T D E Λ : Finset Site} {F : SpinConfiguration 2 → ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem free_average (o : ↥Λ) (hF : Continuous F) (hf : DependsOn F (Λ : Set Site)) :
    (∫ z, sample Λ F z * induced betaChi o Λ z ∂XY.product ↥Λ) /
        (∫ z, induced betaChi o Λ z ∂XY.product ↥Λ) =
      ∫ σ, F σ ∂(XY.freeLaw betaChi Λ).toMeasure := by
  refine (average_induced betaChi o (Finset.Subset.refl Λ) hF hf).trans ?_
  let G : C(SpinConfiguration 2,ℝ) := ⟨F, hF⟩
  change (∫ σ, G σ ∂(volumeLaw betaChi Λ 0 (Stress.Fixed.exterior 0)).toMeasure) =
    ∫ σ, G σ ∂(volumeLaw betaChi Λ 0 XY.aligned).toMeasure
  rw [integral_volumeLaw, integral_volumeLaw]
  refine congrArg (finiteExpectation betaChi Λ 0) (funext fun ξ => hf fun x hx => ?_)
  have hx' : x ∈ Λ := hx
  simp only [fillRegion, dite_eq_left hx']

theorem pin (hs : S ⊆ D) (hD : neighborhood D ⊆ Λ) (h : S ⊆ Λ)
    (hF : Continuous F) (hf : DependsOn F (Λ : Set Site)) (hd : DependsOn F (D : Set Site)ᶜ)
    (o : ↥Λ) (a : ↥Λ → Circle) :
    pinned (region Λ S) (fun z => sample Λ F z * induced betaChi o Λ z) a /
      (∫ z, induced betaChi o Λ z ∂XY.product ↥Λ) =
      weighted (XY.freeLaw betaChi Λ) D S F (table h a) := by
  let W := induced betaChi o Λ
  have hw : Continuous W := continuous_graphWeight _ _ _
  let M (z : ↥Λ → Circle) := sample Λ F z * W z
  have hm : Continuous M := (continuous_sample hF).mul hw
  have hu : Updates betaChi D (XY.freeLaw betaChi Λ) :=
    updates_iff.mpr (integral_resample_of_interior betaChi hD 0 XY.aligned)
  apply identify hu hs h hF hd
    (f := fun z => pinned (region Λ S) M z / (∫ u, W u ∂XY.product ↥Λ))
    ((continuous_pinned _ hm).div_const _) (fun _ _ he => congrArg (· / _) (pinned_congr _ _ he))
  intro G
  have hl := observe_depends (Finset.Subset.refl S) G
  simp only [← mul_div_assoc, integral_div]
  rw [integral_pinned _ hm (continuous_sample (observe G).continuous) (sample_depends h hl)]
  have hm' (z : ↥Λ → Circle) : sample Λ (observe G) z * M z =
      sample Λ (fun σ => observe G σ * F σ) z * induced betaChi o Λ z :=
    (mul_assoc _ _ _).symm
  simp only [hm']
  refine free_average o (F := fun σ => observe G σ * F σ) ((observe G).continuous.mul hF) ?_
  intro σ τ e
  dsimp only; rw [observe_depends h G e, hf e]

theorem joint_eq (hs : S ⊆ D) (ht : T ⊆ E) (hD : neighborhood D ⊆ Λ)
    (hE : neighborhood E ⊆ Λ) (hd : Disjoint (neighborhood D) E) (h : S ⊆ Λ) (k : T ⊆ Λ)
    (o : ↥Λ) (a b : ↥Λ → Circle) :
    joint (region Λ S) (region Λ T) (induced betaChi o Λ) a b /
        (∫ z, induced betaChi o Λ z ∂XY.product ↥Λ) =
      ∫ σ, likelihood D S σ (table h a) * likelihood E T σ (table k b)
        ∂(XY.freeLaw betaChi Λ).toMeasure := by
  let W := induced betaChi o Λ
  let F (σ) := likelihood D S σ (table h a)
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hf : Continuous F := continuous_curry (table h a) ((continuous_likelihood D S).comp continuous_swap)
  have hu : Updates betaChi E (XY.freeLaw betaChi Λ) :=
    updates_iff.mpr (integral_resample_of_interior betaChi hE 0 XY.aligned)
  have hf' : DependsOn F (E : Set Site)ᶜ := by
    intro σ τ e
    have hr : ∀ i ∈ neighborhood D \ D, σ i = τ i :=
      fun i hi => e i (Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hi).1)
    have hv := channel_on_boundary betaChi (XY.freeLaw betaChi Λ) hs hr (table h a)
    exact (div_left_inj₀ (windowDensity_pos betaChi (XY.freeLaw betaChi Λ) (table h a)).ne').mp hv
  have hdt := hd.mono (hs.trans (subset_neighborhood _)) ht
  refine (identify hu ht k hf hf'
    (f := fun z => joint (region Λ S) (region Λ T) W a z / (∫ u, W u ∂XY.product ↥Λ))
    ((continuous_joint _ _ hw _).div_const _) ?_ ?_ b).trans ?_
  · intro z w e
    refine congrArg (· / _) (pinned_congr _ _ fun i hi => ?_)
    by_cases hi' : i ∈ region Λ S
    · simp only [fixAngles, ite_eq_left hi']
    · simp only [fixAngles, ite_eq_right hi', e i ((Finset.mem_union.mp hi).resolve_left hi')]
  · intro G
    simp only [← mul_div_assoc, integral_div, joint]
    rw [← pinned_integral_mul (region_disjoint hdt) hw (continuous_sample (observe G).continuous)
      (sample_depends k (observe_depends (Finset.Subset.refl T) G))]
    have hg : DependsOn (observe G) (D : Set Site)ᶜ :=
      fun _ _ he => observe_depends ht G fun i hi =>
        he i (fun h' => Finset.disjoint_left.mp hd (subset_neighborhood _ h') hi)
    refine (pin hs hD h (observe G).continuous (observe_depends k G) hg o a).trans ?_
    exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  · exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
