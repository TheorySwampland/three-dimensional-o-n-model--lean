module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Local
public import ONModel3D.StatisticalMechanics.GibbsLimit
public import UniqueCFT.Lattice.Report.Law
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! The microscopic experiment on a finite window and its complete
private table. The density uses the true marginal on the window,
including the effect of the unobserved exterior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Frontier (Bounded)
open LayerBridge.Exterior (read)
open scoped Classical

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Pattern 2 Λ → Law W}

def base (Λ : Finset Site) (W : Type) [MeasurableSpace W] : Measure (Pattern 2 Λ × W) :=
  (reference 2 Λ).prod Measure.count

def density (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : Pattern 2 Λ → Law W)
    (x : Pattern 2 Λ × W) := windowDensity 2 Λ (betaChi,ν) x.1 * (K x.1).mass x.2

def trial (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : Pattern 2 Λ → Law W) :=
  (base Λ W).withDensity (fun x => ENNReal.ofReal (density ν K x))

omit [MeasurableSingletonClass W] in
instance : IsFiniteMeasure (base Λ W) := by unfold base; infer_instance

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem density_pos (x : Pattern 2 Λ × W) : 0 < density ν K x :=
  mul_pos (windowDensity_pos ..) ((K x.1).positive x.2)

theorem measurable_density (hk : ∀ w, Measurable fun η => (K η).mass w) :
    Measurable (density ν K) :=
  measurable_from_prod_countable_left fun w =>
    (windowDensity 2 Λ (betaChi,ν)).continuous.measurable.mul (hk w)

theorem density_integrable (hk : ∀ w, Measurable fun η => (K η).mass w) :
    Integrable (density ν K) (base Λ W) := by
  let u := windowDensity 2 Λ (betaChi,ν)
  refine Integrable.of_bound (measurable_density (ν := ν) hk).aestronglyMeasurable ‖u‖
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (density_pos (ν := ν) (K := K) x).le]
  exact (mul_le_of_le_one_right (windowDensity_nonneg ..) ((K x.1).le_one x.2)).trans
    ((le_abs_self _).trans (u.norm_coe_le_norm x.1))

theorem weighted (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hk : ∀ w, Measurable fun η => (K η).mass w) {f : Pattern 2 Λ × W → ℝ}
    (_hf : Bounded f) :
    (∫ x, f x ∂trial ν K) =
      ∫ x, density ν K x * f x ∂base Λ W := by
  unfold trial
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_density (ν := ν) hk).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos (ν := ν) (K := K) _).le,smul_eq_mul]

theorem integrate_table {B : Type} [MeasurableSpace B] (τ : Measure B) [SFinite τ] (w : B → ℝ)
    (L : B → Law W) (f : B × W → ℝ)
    (hi : Integrable (fun x : B × W => w x.1 * (L x.1).mass x.2 * f x) (τ.prod Measure.count)) :
    (∫ x, w x.1 * (L x.1).mass x.2 * f x ∂τ.prod Measure.count) =
      ∫ η, (L η).mean (fun v => f (η,v)) * w η ∂τ := by
  refine (integral_prod _ hi).trans (integral_congr_ae (.of_forall fun η => ?_))
  dsimp only
  rw [integral_fintype .of_finite,Law.mean,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  rw [mul_assoc,mul_comm (w η)]

theorem table (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hk : ∀ w, Measurable fun η => (K η).mass w) {f : Pattern 2 Λ × W → ℝ}
    (hf : Bounded f) :
    (∫ x, density ν K x * f x ∂base Λ W) =
      ∫ η, (K η).mean (fun w => f (η,w)) * windowDensity 2 Λ (betaChi,ν) η ∂reference 2 Λ := by
  have hi : Integrable (fun x => density ν K x * f x) (base Λ W) := by
    refine (density_integrable (ν := ν) hk).mono' ((measurable_density (ν := ν) hk).mul hf.measurable).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (density_pos (ν := ν) (K := K) _).le (hf.lower _))]
    exact mul_le_of_le_one_right (density_pos (ν := ν) (K := K) _).le (hf.upper _)
  exact integrate_table (reference 2 Λ) (windowDensity 2 Λ (betaChi,ν)) K f hi

theorem mean (hν : IsFreeBoundaryState betaChi ν)
    (hk : ∀ w, Measurable fun η => (K η).mass w) {f : Pattern 2 Λ × W → ℝ}
    (hf : Bounded f) :
    (∫ x, f x ∂trial ν K) =
      ∫ σ, (K (read Λ σ)).mean (fun w => f (read Λ σ,w)) ∂ν.toMeasure := by
  have hm : Measurable (fun η => (K η).mean (fun w => f (η,w))) :=
    Finset.measurable_fun_sum _ fun w _ =>
      (hk w).mul (hf.measurable.comp (measurable_id.prodMk measurable_const))
  exact (weighted ν hk hf).trans ((table ν hk hf).trans
    (integral_window (resamplesWindow_of_gibbs (free_isGibbs hν) Λ) hm).symm)

theorem probability (hν : IsFreeBoundaryState betaChi ν)
    (hk : ∀ w, Measurable fun η => (K η).mass w) : IsProbabilityMeasure (trial ν K) := by
  have he := mean hν hk (f := fun _ => 1) ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  simp only [Law.mean,mul_one,Law.total,integral_const,probReal_univ,smul_eq_mul] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
