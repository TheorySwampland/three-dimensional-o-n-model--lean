module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Markov
import Mathlib.Tactic.Ring

/-! Integrate a remote tilt against the joint law and against the
product of its marginals. The product keeps the inside law fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory Finset
open Equator.Prior.Volume (Weight Config haar mean mean_mul mean_inter integral_mean
  integral_mul blend_of_notMem info_depends)
open Turn (ensemble)

variable {w v : Weight} {S D : Finset Site} {R : Config → ℝ}

def independent (w : Weight) (S D : Finset Site) (σ : Config) := w.dens S σ * w.dens D σ

theorem continuous_independent (w : Weight) (S D : Finset Site) :
    Continuous (independent w S D) := (w.continuous_dens S).mul (w.continuous_dens D)

theorem joint_mean (he : ∀ σ, v.f σ = R σ * w.f σ)
    (hd : DependsOn R (D : Set Site)) (S : Finset Site) :
    mean S (fun σ => R σ * w.dens (S ∪ D) σ) = v.dens S := by
  have h : DependsOn R (↑(S ∪ D) : Set Site) :=
    fun _ _ hh => hd fun x hx => hh x (mem_union_right _ hx)
  have hm : (fun σ => R σ * w.dens (S ∪ D) σ) = v.dens (S ∪ D) := by
    funext σ
    change R σ * mean (S ∪ D) w.f σ = mean (S ∪ D) v.f σ
    rw [funext he,mean_mul h]
  rw [hm,v.mean_dens subset_union_left]

theorem product_mean (w : Weight) (hs : Disjoint S D) (hd : DependsOn R (D : Set Site))
    (hc : Continuous R) :
    mean S (fun σ => R σ * independent w S D σ) = fun σ => w.dens S σ * w.expect R := by
  have he : DependsOn (fun σ => R σ * w.dens D σ) (D : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hd h) (w.dens_depends D h)
  have hm : (fun σ => R σ * independent w S D σ) =
      fun σ => w.dens S σ * (R σ * w.dens D σ) := by
    funext σ
    rw [independent,mul_left_comm]
  funext σ
  rw [hm,mean_mul (w.dens_depends S),mean_inter he,disjoint_iff_inter_eq_empty.mp hs,
    w.expect_mean hc hd]
  congr 1

theorem product_integral (w : Weight) (hs : Disjoint S D) (hd : DependsOn R (D : Set Site))
    (hc : Continuous R) :
    (∫ σ, R σ * independent w S D σ ∂haar) = w.expect R := by
  rw [← integral_mean (f := fun σ => R σ * independent w S D σ) S (hc.mul (continuous_independent w S D)),product_mean w hs hd hc,
    integral_mul_const,Weight.dens,integral_mean S w.continuous,w.one,one_mul]

theorem unit_integral (w : Weight) (S : Finset Site) :
    (∫ σ, w.dens S σ ∂haar) = 1 :=
  (integral_mean S w.continuous).trans w.one

theorem product_one (w : Weight) (hs : Disjoint S D) :
    (∫ σ, independent w S D σ ∂haar) = 1 := by
  have h := product_integral w hs (R := fun _ => 1) (fun _ _ _ => rfl) continuous_const
  simpa only [one_mul,w.expect_const] using h

theorem information (w : Weight) (hs : Disjoint S D) :
    Equator.Prior.cmi (ensemble w) ∅ S D =
      ∫ σ, w.dens (S ∪ D) σ * (Real.log (w.dens (S ∪ D) σ) -
        Real.log (independent w S D σ)) ∂haar := by
  rw [Cut.info_eq w ∅ hs,empty_union,empty_union,
    w.expect_mean (w.continuous_info S D) (info_depends w (Subset.refl _))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Weight.info,disjoint_iff_inter_eq_empty.mp hs,w.dens_empty,Real.log_one,
    independent,Real.log_mul (w.dens_pos _ σ).ne' (w.dens_pos _ σ).ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
