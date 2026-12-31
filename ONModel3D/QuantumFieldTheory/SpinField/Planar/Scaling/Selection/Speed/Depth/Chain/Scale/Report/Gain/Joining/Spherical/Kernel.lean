module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Kelvin

/-! Scalar primary covariance, smooth compact moment densities and half-space positivity supply all the real magnetic data, including the orbit bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Critical.Interaction (Conformal)
open FirstZero.Ball (RealWord integrate exists_action)
open Transformation.Vector (lift lift_inversion project_good project_lift sum_supported)

variable {G : Reference.Source}

theorem covariance (hm : Reference.Generates G Q) (h : RepresentsCompactMoments Q K)
    (hk : Conformal K Δ) : ConformalLaw Q Δ := by
  intro n f hf
  constructor
  · intro U b r hU hr
    let s : Spacing := ⟨r,hr⟩
    exact ⟨_,similarity_law U hU b s hm h hk f hf,fun i =>
      Transformation.Similarity.test_apply U hU b s Δ (f i)⟩
  intro h₀
  obtain ⟨T,ht⟩ := exists_action Δ
  refine ⟨fun i => lift T (f i),law_powers hm _ _ ?_,fun i => ?_⟩
  · intro a m
    rw [show (∑ i, a i • lift T (f i)) = lift T (∑ i, a i • f i) by
      simp only [map_sum,map_smul]]
    refine component_powers (products hm) _ _ m fun l => ?_
    simp only [project_lift]
    have hu := sum_supported hf (D := {0}ᶜ)
      (fun i => Set.subset_compl_singleton_iff.mpr (h₀ i)) a Finset.univ
    have hM (k : ℕ) (b : Fin k → Fin 2) (u : Fin k → RealTest)
        (hc : ∀ i, HasCompactSupport ⇑(u i)) :
        RealWord Q b u = integrate (K k b) u := (h k b u hc).2
    exact Transformation.Kelvin.realWord_eq hk hM ht l _
      (fun i => project_good hu.1 (Set.subset_compl_singleton_iff.mp hu.2) (l i))
  · have hg := lift_inversion ht (hf i) (h₀ i)
    exact ⟨image_eq_zero_of_notMem_tsupport hg.2.1,fun x _ => hg.2.2 x⟩

theorem of_kernel (hm : Reference.Generates G Q) (h : RepresentsCompactMoments Q K)
    (hs : Smooth K) (hp : PlanePositive Q) (hk : Conformal K Δ) :
    Data Q K Δ :=
  of_field (products hm) h (covariance hm h hk) (conformal (products hm) h hs hp hk)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
