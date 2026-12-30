module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Basic
import Mathlib.Tactic.FieldSimp

/-! Event bounds for likelihood corrections. A conditional likelihood
relative to the actual weight has exponential mean one, including
when the conditional law is taken from a different volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open Finset MeasureTheory
open Equator.Prior.Volume (Config Weight haar integrable integral_mean_mul integral_mean
  union_eq inter_eq)
open Equator.Prior.Sheet (Tame)
open Turn (ensemble)
open scoped ENNReal

variable {J P T S R : Finset Site} {δ : ℝ} {F : Config → ℝ} (w q : Weight)

theorem average (F : Config → ℝ) : (∫ σ, F σ ∂(ensemble w).toMeasure) = w.expect F := by
  change (∫ σ, F σ ∂haar.withDensity (fun τ => ENNReal.ofReal (w.f τ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul w.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun σ => by
    dsimp only
    rw [ENNReal.toReal_ofReal (w.pos σ).le,smul_eq_mul,mul_comm])

def gain (J P T : Finset Site) (σ : Config) :=
  Real.log (w.dens (J ∪ P ∪ T) σ) + Real.log (w.dens J σ) -
    Real.log (w.dens (J ∪ P) σ) - Real.log (w.dens (J ∪ T) σ)

theorem gain_info (hd : Disjoint P T) : gain w J P T = w.info (J ∪ P) (J ∪ T) := by
  funext σ
  rw [Weight.info,union_eq,inter_eq hd,gain]

theorem gain_continuous (J P T : Finset Site) : Continuous (gain w J P T) :=
  (((w.continuous_log _).add (w.continuous_log _)).sub (w.continuous_log _)).sub
    (w.continuous_log _)

theorem gain_depends (hh : J ∪ P ∪ T ⊆ S) : DependsOn (gain w J P T) (S : Set Site) := by
  intro σ τ h
  have hd (R : Finset Site) (hr : R ⊆ S) : w.dens R σ = w.dens R τ :=
    w.dens_depends R fun i hi => h i (hr hi)
  rw [gain,gain,hd _ hh,hd J (by grind),hd (J ∪ P) (by grind),hd (J ∪ T) (by grind)]

theorem normalized (hδ : 0 < δ) (hd : δ ≤ 1/2) (hf : Continuous F)
    (h : w.expect (fun σ => Real.exp (F σ)) = 1) : Tame (ensemble w).toMeasure F 2 δ :=
  (Tame.of_exp (integrable hf _) (integrable hf.rexp _)
    ((average w _).trans h)).mono le_rfl zero_le_two hd hδ

theorem negative (J : Finset Site) (ht : Disjoint P T) (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    Tame (ensemble w).toMeasure (fun σ => -gain w J P T σ) 2 δ := by
  rw [gain_info w ht]
  exact normalized w hδ hd (w.continuous_info _ _).neg (w.expect_exp _ _)

def ratio (S R : Finset Site) (σ : Config) :=
  Real.log (q.dens S σ) - Real.log (q.dens R σ) -
    (Real.log (w.dens S σ) - Real.log (w.dens R σ))

theorem ratio_continuous (S R : Finset Site) : Continuous (ratio w q S R) :=
  ((q.continuous_log _).sub (q.continuous_log _)).sub ((w.continuous_log _).sub (w.continuous_log _))

theorem ratio_exp (h : R ⊆ S) : w.expect (fun σ => Real.exp (ratio w q S R σ)) = 1 := by
  let g := fun σ => w.dens R σ / q.dens R σ
  have hg : Continuous g := (w.continuous_dens R).div (q.continuous_dens R) fun σ =>
    (q.dens_pos _ σ).ne'
  have hD : DependsOn g (R : Set Site) := fun _ _ he =>
    congrArg₂ (· / ·) (w.dens_depends R he) (q.dens_depends R he)
  have hd : DependsOn (fun σ => Real.exp (ratio w q S R σ)) (S : Set Site) := by
    intro σ τ hs
    have hr : ∀ i ∈ (R : Set Site), σ i = τ i := fun i hi => hs i (h hi)
    dsimp only
    rw [ratio,ratio,w.dens_depends S hs,q.dens_depends S hs,w.dens_depends R hr,q.dens_depends R hr]
  rw [w.expect_mean (ratio_continuous w q S R).rexp hd]
  have he (σ : Config) : Real.exp (ratio w q S R σ) * w.dens S σ = q.dens S σ * g σ := by
    have hw := (w.dens_pos S σ).ne'
    have h₀ := (w.dens_pos R σ).ne'
    rw [ratio,Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log (w.dens_pos _ _),
      Real.exp_log (w.dens_pos _ _),Real.exp_log (q.dens_pos _ _),Real.exp_log (q.dens_pos _ _)]
    unfold g
    field_simp
  simp only [he]
  rw [← integral_mean_mul (q.continuous_dens S) hg hD,q.mean_dens h]
  have he' (σ : Config) : q.dens R σ * g σ = w.dens R σ :=
    mul_div_cancel₀ _ (q.dens_pos _ _).ne'
  simp only [he']
  exact (integral_mean R w.continuous).trans w.one

theorem ratio_tame (h : R ⊆ S) (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    Tame (ensemble w).toMeasure (ratio w q S R) 2 δ :=
  normalized w hδ hd (ratio_continuous w q S R) (ratio_exp w q h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
end
