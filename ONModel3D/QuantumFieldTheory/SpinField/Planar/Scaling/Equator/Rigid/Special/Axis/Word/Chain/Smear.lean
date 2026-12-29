module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIHolomorphicSmearing

/-! Integrate a tube value against a spatial test on the same path.
The path domain is independent of the spatial coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory Set
open QFTInfra.Foundation QFTInfra.Foundation.Tube
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place_time)
open Projection.Entire.Energy.Insertion
open OSReconstruction OSReconstruction.OSIIChapterVI

variable {k : ℕ} {X : Config 2 k} {ε : ℝ} {z : ℂ}
    {F : ComplexConfig 2 k → ℂ} {φ : (Fin k → Plane) → ℝ}

def points (u : Fin k → ℝ) (y : Fin k → Plane) : Config 2 k :=
  fun i => Reading.event.symm (u i,y i)

theorem points_time (u : Fin k → ℝ) (y : Fin k → Plane) (i : Fin k) :
    points u y i 0 = u i := place_time _ _

theorem points_continuous (k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × (Fin k → Plane) => points p.1 p.2) :=
  continuous_pi fun i => Reading.event.symm.continuous.comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

def spatialAt (X : Config 2 k) : (Fin k → Plane) → Config 2 k :=
  points (fun i => X i 0)

theorem spatialAt_domain (X : Config 2 k) (ε : ℝ) (y : Fin k → Plane) :
    Ordered.domain (spatialAt X y) ε = Ordered.domain X ε := by
  simp only [Ordered.domain,spatialAt,points_time]

theorem path_points (X : Config 2 k) (ε : ℝ) :
    Continuous (fun p : ℂ × (Fin k → Plane) => Ordered.path (spatialAt X p.2) ε p.1) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hc : Continuous (fun p : ℂ × (Fin k → Plane) => spatialAt X p.2) :=
    (points_continuous k).comp (continuous_const.prodMk continuous_snd)
  by_cases hj : j = 0 <;> simp only [Ordered.path,hj,ite_true,ite_false] <;> fun_prop

def smear (F : ComplexConfig 2 k → ℂ) (φ : (Fin k → Plane) → ℝ)
    (X : Config 2 k) (ε : ℝ) (z : ℂ) : ℂ :=
  ∫ y, F (Ordered.path (spatialAt X y) ε z) * (φ y : ℂ)

theorem smear_differentiable (hf : DifferentiableOn ℂ F (forwardTube 2 k))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (X : Config 2 k) (he : 0 < ε) :
    DifferentiableOn ℂ (smear F φ X ε) (Ordered.domain X ε) := by
  have hmem (w : ℂ) (hw : w ∈ Ordered.domain X ε) (y : Fin k → Plane) :
      Ordered.path (spatialAt X y) ε w ∈ forwardTube 2 k :=
    Ordered.path_forward he (by rwa [spatialAt_domain])
  have hh : ContinuousOn (fun p : ℂ × (Fin k → Plane) =>
      F (Ordered.path (spatialAt X p.2) ε p.1)) (Ordered.domain X ε ×ˢ univ) :=
    hf.continuousOn.comp (path_points X ε).continuousOn (fun p hp => hmem p.1 hp.1 p.2)
  let e (p : Fin 1 → ℂ) := p 0
  let j (w : ℂ) (_ : Fin 1) := w
  have hd : Differentiable ℂ e := differentiable_apply 0
  have hj : Differentiable ℂ j := differentiable_pi.mpr fun _ => differentiable_id
  have hi : DifferentiableOn ℂ (fun u => smear F φ X ε (e u))
      (e ⁻¹' Ordered.domain X ε) := by
    apply differentiableOn_integral_of_compact_domination volume
      ((Ordered.domain_open X ε).preimage hd.continuous)
      (fun u y => F (Ordered.path (spatialAt X y) ε (e u)) * (φ y : ℂ))
    · have hu : Continuous (fun p : (Fin 1 → ℂ) × (Fin k → Plane) => (e p.1,p.2)) :=
        (hd.continuous.comp continuous_fst).prodMk continuous_snd
      exact (hh.comp hu.continuousOn (fun _ h => h)).mul
        (Complex.continuous_ofReal.comp (hφ.comp continuous_snd)).continuousOn
    · intro y
      exact (hf.comp ((Ordered.path_diff _ _).comp hd).differentiableOn
        (fun u h => hmem (e u) h y)).mul_const (φ y : ℂ)
    intro K hK hs
    have hsub : e '' K ⊆ Ordered.domain X ε := image_subset_iff.mpr hs
    obtain ⟨A,hA⟩ := ((hK.image hd.continuous).prod hc.isCompact).exists_bound_of_continuousOn
      (hh.mono (prod_mono hsub (subset_univ _)))
    refine ⟨fun y => A * ‖φ y‖,(hφ.integrable_of_hasCompactSupport hc).norm.const_mul A,?_⟩
    intro u hu y
    rw [norm_mul,Complex.norm_real]
    by_cases hy : y ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (hA (e u,y) ⟨mem_image_of_mem _ hu,hy⟩) (norm_nonneg _)
    simp only [image_eq_zero_of_notMem_tsupport hy,norm_zero,mul_zero,le_refl]
  exact hi.comp hj.differentiableOn (fun _ h => h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
