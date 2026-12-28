module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Moment
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two measures on the square

Horizontal sweeps and radial sweeps both start with a unit spin and a
uniform variable in the unit interval. Their weights differ.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open MeasureTheory StatisticalMechanics

namespace Disk

abbrev Side := Set.Icc (-1 : ℝ) 1
abbrev Square := Side × Side
abbrev Source := Spin 2 × unitInterval

def law : Measure Source := (sphereLaw 2).prod volume

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem integrable {f : Source → ℝ} (hf : Continuous f) : Integrable f law :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def evaluate (w : C(Source, ℝ)) (z : C(Source, Square)) : C(Square, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, w x * f (z x) ∂law
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable (w.continuous.mul (f.continuous.comp z.continuous)))
          (integrable (w.continuous.mul (g.continuous.comp z.continuous)))
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, integral_const_mul] }
    ‖w‖ (by
      intro f
      change ‖∫ x, w x * f (z x) ∂law‖ ≤ _
      have h (x : Source) : ‖w x * f (z x)‖ ≤ ‖w‖ * ‖f‖ :=
        (norm_mul _ _).trans_le (mul_le_mul (w.norm_coe_le_norm x)
          (f.norm_coe_le_norm (z x)) (norm_nonneg _) (norm_nonneg _))
      simpa only [probReal_univ, one_mul, mul_one] using
        norm_integral_le_of_norm_le_const (μ := law) (f := fun x => w x * f (z x))
          (ae_of_all _ h))

theorem evaluate_apply (w : C(Source, ℝ)) (z : C(Source, Square)) (f : C(Square, ℝ)) :
    evaluate w z f = ∫ x, w x * f (z x) ∂law := rfl

theorem coordinate_le (i : Fin 2) (σ : Spin 2) : |σ.val i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le σ.val i).trans_eq (norm_eq_of_mem_sphere σ)

def coordinate (i : Fin 2) : C(Source, Side) :=
  ⟨fun x => ⟨x.1.val i, abs_le.mp (coordinate_le i x.1)⟩,
    by
      have he : Continuous (fun x : Source => x.1.val) :=
        (continuous_subtypeVal : Continuous (fun σ : Spin 2 => σ.val)).comp continuous_fst
      let L : SpinSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (L.continuous.comp he).subtype_mk _⟩

def shrunk (i : Fin 2) : C(Source, Side) :=
  ⟨fun x => ⟨x.2.val * x.1.val i, abs_le.mp (by
      rw [abs_mul, abs_of_nonneg x.2.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) x.2.property.2).trans (coordinate_le i x.1))⟩,
    ((continuous_subtypeVal.comp continuous_snd).mul
      (continuous_subtypeVal.comp (coordinate i).continuous)).subtype_mk _⟩

def horizontal (i j : Fin 2) : C(Square, ℝ) →L[ℝ] ℝ :=
  evaluate ⟨fun x => ((coordinate i x).val)^2,
    (continuous_subtypeVal.comp (coordinate i).continuous).pow 2⟩
    ((shrunk i).prodMk (coordinate j))

def radial (i j : Fin 2) : C(Square, ℝ) →L[ℝ] ℝ :=
  evaluate ⟨fun x => x.2.val, continuous_subtypeVal.comp continuous_snd⟩
    ((shrunk i).prodMk (shrunk j))

theorem unit_integral (f : ℝ → ℝ) :
    ∫ p : unitInterval, f p.val = ∫ p in (0 : ℝ)..1, f p := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal f, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

theorem evaluate_fubini (w : C(Source, ℝ)) (z : C(Source, Square)) (F : C(Square, ℝ)) :
    evaluate w z F = ∫ σ : Spin 2, ∫ p : unitInterval, w (σ,p) * F (z (σ,p)) ∂volume ∂sphereLaw 2 :=
  integral_prod _ (integrable (w.continuous.mul (F.continuous.comp z.continuous)))

theorem evaluate_fubini' (w : C(Source, ℝ)) (z : C(Source, Square)) (F : C(Square, ℝ)) :
    evaluate w z F = ∫ p : unitInterval, ∫ σ : Spin 2, w (σ,p) * F (z (σ,p)) ∂sphereLaw 2 ∂volume :=
  integral_prod_symm _ (integrable (w.continuous.mul (F.continuous.comp z.continuous)))

theorem horizontal_apply (i j : Fin 2) (F : C(Square, ℝ)) (f : ℝ → ℝ → ℝ)
    (h : ∀ x y : Side, F (x,y) = f x.val y.val) :
    horizontal i j F = ∫ σ : Spin 2, (σ.val i)^2 *
      (∫ p in (0 : ℝ)..1, f (p * σ.val i) (σ.val j)) ∂sphereLaw 2 := by
  rw [horizontal, evaluate_fubini]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (∫ p : unitInterval, (σ.val i)^2 * F (shrunk i (σ,p), coordinate j (σ,p))) = _
  dsimp only
  rw [integral_const_mul, ← unit_integral]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun p => h _ _))

theorem radial_apply (i j : Fin 2) (F : C(Square, ℝ)) (f : ℝ → ℝ → ℝ)
    (h : ∀ x y : Side, F (x,y) = f x.val y.val) :
    radial i j F = ∫ p in (0 : ℝ)..1, p *
      ∫ σ : Spin 2, f (p * σ.val i) (p * σ.val j) ∂sphereLaw 2 := by
  rw [radial, evaluate_fubini', ← unit_integral]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (∫ σ : Spin 2, p.val * F (shrunk i (σ,p), shrunk j (σ,p)) ∂sphereLaw 2) = _
  rw [integral_const_mul]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun σ => h _ _))

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
