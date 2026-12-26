module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! Differentiation of a finite-volume mean along a smooth two-component field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane

open MeasureTheory LeeYang
open ExternalField.Decay (continuous_coord graphAction)
open Stiffness.Slab (profile)
open PhaseDiagram.Infrared (hasDerivAt_integral_compact)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def source (f g : V → ℝ) (σ : V → Spin N) := projection f A.i σ + projection g A.j σ

theorem continuous_source (f g : V → ℝ) : Continuous (source A f g) :=
  (continuous_projection f A.i).add (continuous_projection g A.j)

theorem energy_eq (f g : V → ℝ) : energy A f g = fun σ => A.action 0 σ + source A f g σ := by
  funext σ
  simp [Frame.action, energy, field, graphAction, profile, source, projection, add_mul,
    Finset.sum_add_distrib, add_assoc]

theorem source_scale (f g : V → ℝ) (t : ℝ) :
    source A (t • f) (t • g) = fun σ => t * source A f g σ := by
  funext σ
  simp only [source, projection, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

variable {f g f' g' : ℝ → V → ℝ}

omit [DecidableEq V] in
theorem continuous_projection_path (hf : ∀ x, Continuous (fun t => f t x)) (i : Fin N) :
    Continuous (fun p : ℝ × (V → Spin N) => projection (f p.1) i p.2) :=
  continuous_finsetSum _ fun x _ => ((hf x).comp continuous_fst).mul
    ((continuous_coord x i).comp continuous_snd)

theorem continuous_source_path (hf : ∀ x, Continuous (fun t => f t x))
    (hg : ∀ x, Continuous (fun t => g t x)) :
    Continuous (fun p : ℝ × (V → Spin N) => source A (f p.1) (g p.1) p.2) :=
  (continuous_projection_path hf A.i).add (continuous_projection_path hg A.j)

theorem continuous_energy_path (hf : ∀ x, Continuous (fun t => f t x))
    (hg : ∀ x, Continuous (fun t => g t x)) :
    Continuous (fun p : ℝ × (V → Spin N) => energy A (f p.1) (g p.1) p.2) := by
  simp only [energy_eq]
  exact ((continuous_action A _).comp continuous_snd).add (continuous_source_path A hf hg)

omit [DecidableEq V] in
theorem deriv_projection (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (i : Fin N) (t : ℝ) (σ : V → Spin N) :
    HasDerivAt (fun s => projection (f s) i σ) (projection (f' t) i σ) t :=
  HasDerivAt.fun_sum fun x _ => (hf t x).mul_const _

theorem deriv_energy (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hg : ∀ t x, HasDerivAt (fun s => g s x) (g' t x) t) (t : ℝ) (σ : V → Spin N) :
    HasDerivAt (fun s => energy A (f s) (g s) σ) (source A (f' t) (g' t) σ) t := by
  simp only [energy_eq]
  exact ((deriv_projection hf A.i t σ).fun_add (deriv_projection hg A.j t σ)).const_add _

section General

variable {F : (V → Spin N) → ℝ} {H Z : ℝ → (V → Spin N) → ℝ}

omit [DecidableEq V] in
theorem deriv_moment (hF : Continuous F) (hH : Continuous (Function.uncurry H))
    (hZ : Continuous (Function.uncurry Z)) (hd : ∀ t σ, HasDerivAt (fun s => H s σ) (Z t σ) t)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ σ, F σ * Real.exp (H s σ) ∂prior V N)
      (∫ σ, F σ * Z t σ * Real.exp (H t σ) ∂prior V N) t := by
  have hc (s) : Continuous (H s) := hH.comp (continuous_const.prodMk continuous_id)
  refine hasDerivAt_integral_compact _ (fun s σ => F σ * Z s σ * Real.exp (H s σ))
    (fun s => hF.mul (hc s).rexp) (((hF.comp continuous_snd).mul hZ).mul hH.rexp) ?_ t
  intro s σ
  exact ((hd s σ).exp.const_mul (F σ)).congr_deriv (by ring)

omit [DecidableEq V] in
theorem deriv_expectation (hF : Continuous F) (hH : Continuous (Function.uncurry H))
    (hZ : Continuous (Function.uncurry Z)) (hd : ∀ t σ, HasDerivAt (fun s => H s σ) (Z t σ) t)
    (t : ℝ) :
    HasDerivAt (fun s => mean (H s) F) (covariance (H t) F (Z t)) t := by
  have hp : HasDerivAt (fun s => LeeYang.partition (H s))
      (∫ σ, Z t σ * Real.exp (H t σ) ∂prior V N) t := by
    simpa only [LeeYang.partition, one_mul] using
      deriv_moment (F := fun _ => 1) continuous_const hH hZ hd t
  have hz := (LeeYang.partition_pos (H := H t)
    (hH.comp (continuous_const.prodMk continuous_id))).ne'
  have h := (deriv_moment hF hH hZ hd t).fun_div hp hz
  rw [sq, sub_div, mul_div_mul_right _ _ hz, ← div_mul_div_comm] at h
  exact h

end General

theorem deriv_read (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hg : ∀ t x, HasDerivAt (fun s => g s x) (g' t x) t)
    (hf' : ∀ x, Continuous (fun t => f' t x)) (hg' : ∀ x, Continuous (fun t => g' t x))
    (x : V) (a : Fin N) (t : ℝ) :
    HasDerivAt (fun s => read A (f s) (g s) x a)
      (covariance (energy A (f t) (g t)) (fun σ => (σ x).val a) (source A (f' t) (g' t))) t :=
  deriv_expectation (H := fun s => energy A (f s) (g s)) (Z := fun s => source A (f' s) (g' s))
    (continuous_coord x a)
    (continuous_energy_path A
      (fun y => continuous_iff_continuousAt.mpr fun s => (hf s y).continuousAt)
      (fun y => continuous_iff_continuousAt.mpr fun s => (hg s y).continuousAt))
    (continuous_source_path A hf' hg') (deriv_energy A hf hg) t

theorem continuous_kernel (hf : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t)
    (hg : ∀ t x, HasDerivAt (fun s => g s x) (g' t x) t)
    (hf' : ∀ x, Continuous (fun t => f' t x)) (hg' : ∀ x, Continuous (fun t => g' t x))
    (x y : V) : Continuous (fun t => kernel A (f t) (g t) x y) :=
  continuous_iff_continuousAt.mpr fun t =>
    (deriv_expectation (H := fun s => energy A (f s) (g s)) (Z := fun s => source A (f' s) (g' s))
      ((continuous_coord x A.k).mul (continuous_coord y A.k))
      (continuous_energy_path A
        (fun z => continuous_iff_continuousAt.mpr fun s => (hf s z).continuousAt)
        (fun z => continuous_iff_continuousAt.mpr fun s => (hg s z).continuousAt))
      (continuous_source_path A hf' hg') (deriv_energy A hf hg) t).continuousAt

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane
end
