module

public import ONModel3D.StatisticalMechanics.LeeYang.LimitPair
public import ONModel3D.StatisticalMechanics.LeeYang.RealPart
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
public import ONModel3D.StatisticalMechanics.LeeYang.Interaction
import Mathlib.Tactic.Ring

/-! Comparison in the unique field-free direction for continuous sphere
spins, continuity/last-axis.md, lines 22–34. The real part of the complex
Rayleigh inequality compares covariances before using any spin reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

variable [Fintype I] {H G : (I → Spin N) → ℝ} {f g : I → ℝ} {c : Fin N → ℝ} {τ : ℝ}

theorem Admits.compare {X Y U V : (I → Spin N) → ℝ} {u : Axis I N → ℝ}
    (h : Admits a H) (hu : u ∈ causal I a) (hv : v ∈ causal I a)
    (hX : Continuous X) (hY : Continuous Y) (hU : Continuous U) (hV : Continuous V)
    (hs : ∀ σ, signal a u σ = (X σ : ℂ) - Complex.I * (Y σ : ℂ))
    (ht : ∀ σ, signal a v σ = (U σ : ℂ) - Complex.I * (V σ : ℂ)) :
    covariance H X U ≤ covariance H Y V := by
  obtain ⟨hc,x,P,M,r,_,hd,hr⟩ := h
  have hhp : ∀ᶠ m in atTop, (P m).IsHomogeneous (level I m) ∧
      ∀ e ∈ future I a, (P m).HyperbolicAt e := (eventually_gt_atTop 0).mono hd
  have hh : Continuous (fun σ => H σ + r) := hc.add_const _
  have hp := partition_pos hh
  have hp' : (∫ σ, (Real.exp (H σ + r) : ℂ) ∂prior I N) ≠ 0 := by
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have he := limit_pair (x := x) hhp hu hv hp' hr.tendsto
    (hr.differentiate hu.1).tendsto (hr.differentiate hv.1).tendsto
    ((hr.differentiate hu.1).differentiate hv.1).tendsto
  rw [← covariance_add_const H X U r,← covariance_add_const H Y V r]
  apply covariance_le_of_complex hh hX hY hU hV hp
  simp_rw [hs,ht,integral_complex_ofReal] at he
  exact he

variable {j : Fin N}

theorem signal_signed (haj : a ≠ j) (f : I → ℝ) (t : ℝ) (σ : I → Spin N) :
    signal a (beam f a + t • beam f j) σ =
      ((t * projection f j σ : ℝ) : ℂ) - Complex.I * (projection f a σ : ℂ) := by
  rw [signal_add,signal_smul,signal_projection,signal_projection]
  simp [phase,haj.symm,sub_eq_add_neg,add_comm]

theorem covariance_neg_left (H F G : (I → Spin N) → ℝ) :
    covariance H (fun σ => -F σ) G = -covariance H F G := by
  simp only [covariance,mean,neg_mul,integral_neg,neg_div]
  ring

theorem Admits.abs_covariance_le (h : Admits a H) (haj : a ≠ j)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    |covariance H (projection f j) (projection g j)| ≤
      covariance H (projection f a) (projection g a) := by
  have hc (t : ℝ) (ht : |t| ≤ 1) :
      covariance H (fun σ => t * projection f j σ) (projection g j) ≤
        covariance H (projection f a) (projection g a) := by
    refine h.compare (causal_beam hf haj ht)
      (causal_beam hg haj (show |(1:ℝ)| ≤ 1 by simp))
      ((continuous_projection f j).const_mul _) (continuous_projection _ _)
      (continuous_projection _ _) (continuous_projection _ _) (signal_signed haj f t) ?_
    intro σ
    simpa only [one_mul] using signal_signed haj g 1 σ
  have hp := hc 1 (by simp)
  have hn := hc (-1) (by simp)
  simp only [neg_one_mul,covariance_neg_left] at hn
  exact abs_le'.mpr ⟨by simpa only [one_mul] using hp,hn⟩

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
