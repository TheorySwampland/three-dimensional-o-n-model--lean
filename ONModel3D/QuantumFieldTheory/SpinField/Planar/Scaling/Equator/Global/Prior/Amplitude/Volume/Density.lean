module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Blend
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Marginal densities of one positive continuous weight

The information density of two sets has a negative part of mean at most
one, because its exponential inverse has mean one. In particular the
entropy of the spins is submodular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

/-- A positive continuous probability density for all spins. -/
structure Weight where
  f : Config → ℝ
  continuous : Continuous f
  pos : ∀ σ, 0 < f σ
  one : (∫ σ, f σ ∂haar) = 1

namespace Weight

variable (w : Weight) {S T : Finset Site} {F G : Config → ℝ} {σ : Config}

/-- Density of the spins on `S`. -/
def dens (S : Finset Site) : Config → ℝ := mean S w.f

/-- Expectation in the law with this density. -/
def expect (F : Config → ℝ) : ℝ := ∫ σ, F σ * w.f σ ∂haar

theorem continuous_dens (S : Finset Site) : Continuous (w.dens S) := continuous_mean w.continuous S

theorem dens_pos (S : Finset Site) (σ : Config) : 0 < w.dens S σ := mean_pos w.continuous w.pos S σ

theorem dens_depends (S : Finset Site) : DependsOn (w.dens S) (S : Set Site) := mean_depends' _ _

theorem mean_dens (h : S ⊆ T) : mean S (w.dens T) = w.dens S := mean_mean w.continuous h

theorem dens_empty (σ : Config) : w.dens ∅ σ = 1 := by
  refine Eq.trans ?_ w.one
  exact integral_congr_ae (.of_forall fun τ => congrArg w.f (funext fun x =>
    blend_of_notMem (Finset.notMem_empty x)))

theorem continuous_log (S : Finset Site) : Continuous fun σ => Real.log (w.dens S σ) :=
  (w.continuous_dens S).log fun σ => (w.dens_pos S σ).ne'

theorem expect_mean (hf : Continuous F) (h : DependsOn F (S : Set Site)) :
    w.expect F = ∫ σ, F σ * w.dens S σ ∂haar := by
  have he := integral_mean_mul w.continuous hf h
  simp only [mul_comm _ (F _)] at he
  exact he.symm

theorem expect_mono (hf : Continuous F) (hg : Continuous G) (h : ∀ σ, F σ ≤ G σ) :
    w.expect F ≤ w.expect G :=
  integral_mono (integrable (hf.mul w.continuous) haar) (integrable (hg.mul w.continuous) haar)
    fun σ => mul_le_mul_of_nonneg_right (h σ) (w.pos σ).le

theorem expect_add (hf : Continuous F) (hg : Continuous G) :
    w.expect (fun σ => F σ + G σ) = w.expect F + w.expect G := by
  simp only [expect,add_mul]
  exact integral_add (integrable (hf.mul w.continuous) haar) (integrable (hg.mul w.continuous) haar)

theorem expect_sub (hf : Continuous F) (hg : Continuous G) :
    w.expect (fun σ => F σ - G σ) = w.expect F - w.expect G := by
  simp only [expect,sub_mul]
  exact integral_sub (integrable (hf.mul w.continuous) haar) (integrable (hg.mul w.continuous) haar)

theorem expect_const_mul (c : ℝ) (F : Config → ℝ) :
    w.expect (fun σ => c * F σ) = c * w.expect F := by
  simp only [expect,mul_assoc,integral_const_mul]

theorem expect_const (c : ℝ) : w.expect (fun _ => c) = c := by
  rw [expect,integral_const_mul,w.one,mul_one]

/-- Information density between two sets, given their intersection. -/
def info (S T : Finset Site) (σ : Config) : ℝ :=
  Real.log (w.dens (S ∪ T) σ) + Real.log (w.dens (S ∩ T) σ) -
    Real.log (w.dens S σ) - Real.log (w.dens T σ)

theorem continuous_info (S T : Finset Site) : Continuous (w.info S T) :=
  (((w.continuous_log _).add (w.continuous_log _)).sub (w.continuous_log _)).sub (w.continuous_log _)

theorem exp_neg_info (S T : Finset Site) (σ : Config) : Real.exp (-w.info S T σ) =
    w.dens S σ * w.dens T σ / w.dens (S ∩ T) σ / w.dens (S ∪ T) σ := by
  have h₁ := w.dens_pos S σ
  have h₂ := w.dens_pos T σ
  have h₃ := w.dens_pos (S ∩ T) σ
  have h₄ := w.dens_pos (S ∪ T) σ
  rw [← Real.exp_log (show 0 < w.dens S σ * w.dens T σ / w.dens (S ∩ T) σ / w.dens (S ∪ T) σ by
    positivity),Real.log_div (by positivity) h₄.ne',Real.log_div (by positivity) h₃.ne',
    Real.log_mul h₁.ne' h₂.ne',info]
  exact congrArg Real.exp (by ring)

theorem expect_exp (S T : Finset Site) : w.expect (fun σ => Real.exp (-w.info S T σ)) = 1 := by
  have hs := w.continuous_dens S
  have ht := w.continuous_dens T
  have hi := w.continuous_dens (S ∩ T)
  have hn := fun σ => (w.dens_pos (S ∩ T) σ).ne'
  have hc : Continuous fun σ => Real.exp (-w.info S T σ) :=
    Real.continuous_exp.comp (w.continuous_info S T).neg
  have hd : DependsOn (fun σ => Real.exp (-w.info S T σ)) ((S ∪ T : Finset Site) : Set Site) := by
    intro σ τ h
    simp only [exp_neg_info]
    have hh (U : Finset Site) (hu : U ⊆ S ∪ T) : w.dens U σ = w.dens U τ :=
      w.dens_depends U fun x hx => h x (hu hx)
    rw [hh S Finset.subset_union_left,hh T Finset.subset_union_right,
      hh (S ∩ T) (Finset.inter_subset_left.trans Finset.subset_union_left),
      hh (S ∪ T) (Finset.Subset.refl _)]
  rw [w.expect_mean hc hd]
  have h₁ : (∫ σ, Real.exp (-w.info S T σ) * w.dens (S ∪ T) σ ∂haar) =
      ∫ σ, w.dens S σ * (w.dens T σ / w.dens (S ∩ T) σ) ∂haar := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [exp_neg_info,div_mul_cancel₀ _ (w.dens_pos _ σ).ne',mul_div_assoc]
  have h₂ : DependsOn (fun σ => w.dens T σ / w.dens (S ∩ T) σ) (T : Set Site) := fun σ τ h =>
    congrArg₂ (· / ·) (w.dens_depends T h) (w.dens_depends _ fun x hx =>
      h x (Finset.inter_subset_right hx))
  have h₃ := integral_mean_mul hs (g := fun σ => w.dens T σ / w.dens (S ∩ T) σ) (ht.div hi hn) h₂
  rw [h₁,← h₃,mean_inter (w.dens_depends S) T,
    Finset.inter_comm T S,w.mean_dens Finset.inter_subset_left,
    show (∫ σ, w.dens (S ∩ T) σ * (w.dens T σ / w.dens (S ∩ T) σ) ∂haar) = ∫ σ, w.dens T σ ∂haar from
      integral_congr_ae (.of_forall fun σ => mul_div_cancel₀ _ (hn σ))]
  exact (integral_mean T w.continuous).trans w.one

theorem expect_info_nonneg (S T : Finset Site) : 0 ≤ w.expect (w.info S T) := by
  have hc : Continuous fun σ => Real.exp (-w.info S T σ) :=
    Real.continuous_exp.comp (w.continuous_info S T).neg
  have h := w.expect_mono (F := fun σ => 1 - Real.exp (-w.info S T σ))
    (continuous_const.sub hc) (w.continuous_info S T) (fun σ => by linarith only [Real.add_one_le_exp (-w.info S T σ)])
  rwa [w.expect_sub continuous_const hc,w.expect_const,w.expect_exp,sub_self] at h

theorem expect_negative (S T : Finset Site) :
    w.expect (fun σ => max 0 (-w.info S T σ)) ≤ 1 := by
  have hc : Continuous fun σ => Real.exp (-w.info S T σ) :=
    Real.continuous_exp.comp (w.continuous_info S T).neg
  refine (w.expect_mono (F := fun σ => max 0 (-w.info S T σ))
    (continuous_const.max (w.continuous_info S T).neg) hc fun σ => ?_).trans_eq
    (w.expect_exp S T)
  exact max_le (Real.exp_pos _).le (by linarith only [Real.add_one_le_exp (-w.info S T σ)])

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
