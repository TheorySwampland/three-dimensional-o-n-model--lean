module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Smeared

/-!
# The exponential field in a free region

On a free region that contains a compact test and its mirror image, the
exponential of the smeared field and its image are exponentials of planar
fields. The averaged covariance bound on the finite graph then bounds the
conditional covariance of the two in the free law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open Critical Critical.Interaction Scaling NonGaussian
open Stress.Fixed Stress.Fixed.Shell
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open Stiffness.Markov (overlap)
open NonGaussian.Bridge (freeGraph vacuum)
open NonGaussian.Bridge.Prediction (density mean observedSites)
open NonGaussian.Threshold (betaChi_pos)

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : Spacing} {f : SpinTest 2}
  {Λ : Finset Site}

theorem mirror_mirror (x : Site) : axisReflection 0 0 (axisReflection 0 0 x) = x := by
  simp only [axisReflection, Function.update_idem, Function.update_self, sub_sub_cancel,
    Function.update_eq_self]

theorem plane_sum (Λ : Finset Site) (p : Site → Fin 2 → ℝ) (σ : SpinConfiguration 2) :
    plane (fun x : ↥Λ => p x.val) (fun x => σ x.val) = ∑ x ∈ Λ, ∑ c, p x c * (σ x).val c :=
  Finset.sum_coe_sort Λ fun x => ∑ c, p x c * (σ x).val c

/-- The mirror image of the smeared field is the field with mirrored weights. -/
theorem smeared_mirror (hS : IsRawField S) (hΛ : ∀ x c, load z a f x c ≠ 0 →
    axisReflection 0 0 x ∈ Λ) (σ : SpinConfiguration 2) :
    (z a).val * S a (σ ∘ axisReflection 0 0) f =
      plane (fun x : ↥Λ => load z a f (axisReflection 0 0 x.val)) fun x => σ x.val := by
  classical
  rw [smeared_plane hS a f (Λ.image (axisReflection 0 0)) (fun x c h =>
    Finset.mem_image.mpr ⟨_, hΛ x c h, mirror_mirror x⟩) (σ ∘ axisReflection 0 0),
    plane_sum _ (load z a f) (σ ∘ axisReflection 0 0),
    plane_sum Λ (fun x => load z a f (axisReflection 0 0 x)) σ,
    Finset.sum_image fun x _ y _ h => by
      rw [← mirror_mirror x, h, mirror_mirror]]
  simp only [Function.comp_apply, mirror_mirror]

/-- The exponential of the smeared field. -/
def expField (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (f : SpinTest 2)
    (hf : HasCompactSupport ⇑f) : C(SpinConfiguration 2, ℝ) where
  toFun σ := Real.exp ((z a).val * S a σ f)
  continuous_toFun := by
    obtain ⟨B, R, _, hl⟩ := load_loaded z f hf
    simp only [smeared_plane hS a f (window_finite a R).toFinset fun x c hx =>
      (window_finite a R).mem_toFinset.mpr ((hl a c).support x hx)]
    exact Real.continuous_exp.comp ((plane_cont _).comp
      (continuous_pi fun x => continuous_apply x.val))

theorem expField_apply (hS : IsRawField S) (hf : HasCompactSupport ⇑f)
    (σ : SpinConfiguration 2) : expField hS z a f hf σ = Real.exp ((z a).val * S a σ f) := rfl

theorem expField_inside (hS : IsRawField S) (hf : HasCompactSupport ⇑f)
    (hΛ : ∀ x c, load z a f x c ≠ 0 → x ∈ Λ) :
    inside Λ (expField hS z a f hf) =
      fun η => Real.exp (plane (fun x : ↥Λ => load z a f x.val) η) := by
  funext η
  rw [inside, expField_apply, smeared_plane hS a f Λ hΛ]
  refine congrArg (fun η => Real.exp (plane _ η)) (funext fun x => ?_)
  simp [fillRegion]

theorem mirrored_inside (hS : IsRawField S) (hf : HasCompactSupport ⇑f)
    (hΛ : ∀ x c, load z a f x c ≠ 0 → axisReflection 0 0 x ∈ Λ) :
    inside Λ (mirrored (expField hS z a f hf)) =
      fun η => Real.exp (plane (fun x : ↥Λ => load z a f (axisReflection 0 0 x.val)) η) := by
  funext η
  change Real.exp ((z a).val * S a (fillRegion Λ XY.aligned η ∘ (Normal.axis 0).mirror (2 * 0)) f) = _
  rw [Normal.axis_mirror]
  change Real.exp ((z a).val * S a (fillRegion Λ XY.aligned η ∘ axisReflection 0 0) f) = _
  rw [smeared_mirror hS hΛ]
  refine congrArg (fun η => Real.exp (plane _ η)) (funext fun x => ?_)
  simp [fillRegion]

/-- The conditional covariance of the exponential field and its image. -/
theorem region_defect (hS : IsRawField S) (hf : HasCompactSupport ⇑f) {T : Finset Site}
    (h₁ : ∀ x c, load z a f x c ≠ 0 → x ∈ Λ) (h₂ : ∀ x c, load z a f x c ≠ 0 →
      axisReflection 0 0 x ∈ Λ) (h₃ : ∀ x ∈ T, load z a f x = 0)
    (h₄ : ∀ x ∈ T, load z a f (axisReflection 0 0 x) = 0) {s : ℝ} (hs : 0 < s) :
    (∫ σ, expField hS z a f hf σ * mirrored (expField hS z a f hf) σ
        ∂(XY.freeLaw betaChi Λ).toMeasure) -
      overlap (XY.freeLaw betaChi Λ) T (expField hS z a f hf) (mirrored (expField hS z a f hf)) ≤
      s * cost (freeGraph betaChi_pos.le Λ) (fun x => load z a f x.val)
          (fun x => load z a f (axisReflection 0 0 x.val)) +
        1 / s * cost (freeGraph betaChi_pos.le Λ) (fun x => load z a f x.val)
          (fun x => load z a f (axisReflection 0 0 x.val)) *
          crossing (freeGraph betaChi_pos.le Λ) (observedSites Λ T) (fun x => load z a f x.val)
            (fun x => load z a f (axisReflection 0 0 x.val)) := by
  let G := expField hS z a f hf
  have e₁ := NonGaussian.Bridge.Prediction.free_integral betaChi_pos.le Λ
    (G.continuous.fun_mul (mirrored G).continuous)
  have e₂ := overlap_region betaChi_pos.le Λ T G (mirrored G)
  have h := mean_replace (freeGraph betaChi_pos.le Λ) (observedSites Λ T)
    (h := fun x => load z a f x.val) (k := fun x => load z a f (axisReflection 0 0 x.val))
    (fun x hx => h₃ x.val ((NonGaussian.Bridge.Prediction.mem_observedSites _ _ _).mp hx))
    (fun x hx => h₄ x.val ((NonGaussian.Bridge.Prediction.mem_observedSites _ _ _).mp hx)) hs
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  rw [e₁, e₂, ← sub_div]
  change ((∫ η, inside Λ G η * inside Λ (mirrored G) η * _ ∂_) - _) / _ = _
  rw [expField_inside hS hf h₁, mirrored_inside hS hf h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
