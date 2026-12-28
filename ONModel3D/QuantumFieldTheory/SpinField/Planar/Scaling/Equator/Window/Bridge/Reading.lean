module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Joint

/-! The real conditional mean is a continuous function of the
true spins and report. Only the observed coordinates may affect it. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)

def full (σ : I → Spin 2) := density g 1 σ * Heat.pdf 1 (A.signal σ) y

omit [Fintype I] [DecidableEq I] in
theorem full_cont : Continuous (fun p : (K → ℝ) × (I → Spin 2) => A.full g p.1 p.2) :=
  by
    have hs : Continuous (fun p : (K → ℝ) × (I → Spin 2) => (A.signal p.2, p.1)) :=
      (A.signal_cont.comp continuous_snd).prodMk continuous_fst
    have hd : Continuous (fun p : (K → ℝ) × (I → Spin 2) => density g 1 p.2) :=
      (density_one g).comp continuous_snd
    have hc := hd.mul ((Heat.continuous_pdf 1).comp hs)
    simpa only [Function.comp_def, Pi.mul_def, full] using hc

omit [Fintype I] [DecidableEq I] in
theorem full_at : Continuous (A.full g y) := by
  have hc := (A.full_cont g).comp (show Continuous (fun σ : I → Spin 2 => (y,σ)) by fun_prop)
  simpa only [Function.comp_def] using hc

theorem evidence_eq (ξ : I → Spin 2) (y : K → ℝ) :
    A.evidence g S (ξ,y) = ∫ η, A.full g y (splice S η ξ) ∂LeeYang.prior I 2 := by
  rw [evidence,Tilt.mass]
  exact integral_congr_ae (ae_of_all _ fun η => A.weight_one g S ξ y η)

theorem forecast_mul (F : (I → Spin 2) → ℝ) :
    A.forecast g S ξ y F * A.evidence g S (ξ,y) =
      ∫ η, F (splice S η ξ) * A.full g y (splice S η ξ) ∂LeeYang.prior I 2 := by
  rw [forecast, A.posterior_eq, evidence,div_mul_cancel₀ _ ((A.tilt g S ξ y).mass_pos 1).ne',
    Tilt.moment]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [A.weight_one]
  rfl

theorem forecast_eq (F : (I → Spin 2) → ℝ) :
    A.forecast g S ξ y F =
      (∫ η, F (splice S η ξ) * A.full g y (splice S η ξ) ∂LeeYang.prior I 2) /
        A.evidence g S (ξ,y) :=
  (eq_div_iff (A.evidence_pos g S _).ne').mpr (A.forecast_mul g S ξ y F)

theorem forecast_cont {F : (I → Spin 2) → ℝ} (hf : Continuous F) :
    Continuous (fun p : (I → Spin 2) × (K → ℝ) => A.forecast g S p.1 p.2 F) := by
  simp_rw [A.forecast_eq]
  refine Continuous.div ?_ (A.evidence_continuous g S) (fun p => (A.evidence_pos g S p).ne')
  apply continuousOn_univ.mp
  refine continuousOn_integral_of_compact_support (μ := LeeYang.prior I 2)
    (f := fun (p : (I → Spin 2) × (K → ℝ)) η =>
      F (splice S η p.1) * A.full g p.2 (splice S η p.1)) isCompact_univ ?_ ?_
  · have hs : Continuous (fun u : ((I → Spin 2) × (K → ℝ)) × (I → Spin 2) =>
        splice S u.2 u.1.1) :=
      (continuous_splice S).comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    exact ((hf.comp hs).mul ((A.full_cont g).comp
      ((continuous_snd.comp continuous_fst).prodMk hs))).continuousOn
  exact fun _ z _ hz => (hz (Set.mem_univ z)).elim

theorem forecast_bound {F : (I → Spin 2) → ℝ} {M : ℝ} (hb : ∀ η, |F η| ≤ M) :
    |A.forecast g S ξ y F| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := A.posterior g S ξ y)
    (f := fun η => F (splice S η ξ)) (C := M)
    (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact hb _)
  simpa only [forecast, Real.norm_eq_abs, probReal_univ,mul_one] using h

theorem forecast_at {F : (I → Spin 2) → ℝ} (hf : Continuous F) :
    Continuous (fun ξ => A.forecast g S ξ y F) := by
  have hc := (A.forecast_cont g S hf).comp (show Continuous
    (fun σ : I → Spin 2 => (σ,y)) by fun_prop)
  simpa only [Function.comp_def] using hc

theorem forecast_splice (F : (I → Spin 2) → ℝ) (η : I → Spin 2) :
    A.forecast g S (splice S η ξ) y F = A.forecast g S ξ y F := by
  have he (ζ : I → Spin 2) : splice S ζ (splice S η ξ) = splice S ζ ξ := by
    funext i
    by_cases hi : i ∈ S <;> simp [splice,hi]
  simp only [A.forecast_eq,A.evidence_eq,he]

theorem cov_cont (i j : Fin 2) (a b : I) :
    Continuous (fun p : (I → Spin 2) × (K → ℝ) => A.cov g S p.1 p.2 i j a b) :=
  (A.forecast_cont g S ((coord_cont i a).fun_mul (coord_cont j b))).sub
    ((A.forecast_cont g S (coord_cont i a)).mul (A.forecast_cont g S (coord_cont j b)))

omit [Fintype I] [DecidableEq I] in
theorem coord_bound (i : Fin 2) (a : I) (σ : I → Spin 2) : |coord i a σ| ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq (σ a).val
  rw [norm_eq_of_mem_sphere,one_pow] at h
  have hs := Finset.single_le_sum (f := fun i => ‖(σ a).val i‖^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.mpr (by
    rw [← pow_two,← sq_abs]
    exact hs.trans_eq h.symm)

theorem cov_bound (i j : Fin 2) (a b : I) : |A.cov g S ξ y i j a b| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hp (σ) : |coord i a σ * coord j b σ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (coord_bound j b _)).trans (coord_bound i a _)
  exact (add_le_add (A.forecast_bound g S ξ y hp)
    ((mul_le_of_le_one_right (abs_nonneg _) (A.forecast_bound g S ξ y (coord_bound j b))).trans
      (A.forecast_bound g S ξ y (coord_bound i a)))).trans_eq one_add_one_eq_two

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
