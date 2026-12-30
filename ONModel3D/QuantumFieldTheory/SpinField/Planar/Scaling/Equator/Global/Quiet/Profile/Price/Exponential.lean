module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local exponential bound for the absolute value of a real
magnetic window, also on the graph left by a family of cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open NonGaussian MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Finset Site} {a b : Site → ℝ}
    {s : ℕ} {B C r : ℝ} {X Y : Observable}

def probe (D : Finset Site) (a : Site → ℝ) : Observable :=
  fun σ => ∑ z ∈ D, a z * (σ z).val 0

def envelope (r : ℝ) (X : Observable) : Observable := fun σ => exp (2/r * |X σ|)

structure Exponential (D : Finset Site) (a : Site → ℝ) (X : Observable) (r C : ℝ) : Prop where
  range : r ∈ Ioc (0:ℝ) 1
  bounded : IsBoundedObservable X
  bound : mean D a (envelope r X) ≤ C

theorem exp_bounded (h : IsBoundedObservable X) :
    IsBoundedObservable (fun σ => exp (X σ)) := by
  obtain ⟨A,ha⟩ := h.2
  exact ⟨measurable_exp.comp h.1,exp A,fun σ => (abs_exp _).le.trans
    (exp_le_exp.mpr ((le_abs_self _).trans (ha σ)))⟩

theorem envelope_bounded (h : IsBoundedObservable X) (r : ℝ) :
    IsBoundedObservable (envelope r X) := exp_bounded (h.abs.smul (2/r))

theorem mean_mono (D : Finset Site) (a : Site → ℝ)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) (h : X ≤ Y) :
    mean D a X ≤ mean D a Y := by
  rw [mean_eq,mean_eq]
  have hw := weight_bounded D a
  exact div_le_div_of_nonneg_right (integral_mono ((hx.mul hw).integrable _)
    ((hy.mul hw).integrable _) fun σ => mul_le_mul_of_nonneg_right (h σ) (weight_pos _ _ _).le)
    (mass_pos _ _).le

theorem mean_add (D : Finset Site) (a : Site → ℝ)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    mean D a (X+Y) = mean D a X + mean D a Y := by
  have hw := weight_bounded D a
  simp only [mean_eq,Pi.add_apply,add_mul,
    integral_add ((hx.mul hw).integrable _) ((hy.mul hw).integrable _),add_div]

theorem mean_smul (D : Finset Site) (a : Site → ℝ) (r : ℝ) (X : Observable) :
    mean D a (r • X) = r * mean D a X := by
  simp only [mean_eq,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,mul_div_assoc]

theorem weight_eq_exp (D : Finset Site) (b : Site → ℝ) (σ : SpinConfiguration 2) :
    weight D b σ = exp (probe D b σ) := by
  simp only [weight,Screen.Positive.Exterior.signal,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,exp_zero,mul_one,probe]
  rw [Finset.sum_coe_sort D (fun z => b z * (σ z).val 0)]

theorem probe_bounded (D : Finset Site) (b : Site → ℝ) : IsBoundedObservable (probe D b) := by
  apply IsBoundedObservable.of_continuous
  unfold probe
  fun_prop

theorem Local.exponential (hl : Local ν s B C) (x : Site) (D : Finset Site)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ y ∈ move x (box (8*s)), a y ≤ B / Report.unit ν s)
    (h₂ : ∀ y ∉ move x (box s), b y = 0)
    (h₃ : ∀ y ∈ move x (box s), a y + 2/r * b y ≤ B / Report.unit ν s) :
    Exponential D a (probe D b) r (2*C) := by
  let v := (2/r) • b
  have hp : 0 < 2/r := div_pos two_pos hr.1
  have hv : 0 ≤ v := smul_nonneg hp.le hb
  have hs : ∀ y ∉ move x (box s), v y = 0 :=
    fun y hy => by simp [v,h₂ y hy]
  obtain ⟨hu,hd⟩ := hl.both x D a v ha hv h₁ hs h₃
  have hh := weight_bounded D v
  have hk := weight_bounded D (-v)
  refine ⟨hr,probe_bounded D b,(mean_mono D a (envelope_bounded (probe_bounded D b) r)
    (hh.add hk) ?_).trans ?_⟩
  · intro σ
    have he : probe D v σ = 2/r * probe D b σ := by
      simp only [probe,v,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    have hn : probe D (-v) σ = -probe D v σ := by
      simp only [probe,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    have hu' : 2/r * |probe D b σ| = |2/r * probe D b σ| := by
      rw [abs_mul,abs_of_pos hp]
    rw [envelope,Pi.add_apply,weight_eq_exp,weight_eq_exp,hn,he,hu']
    exact Real.exp_abs_le _
  rw [mean_add D a hh hk,two_mul]
  exact add_le_add hu hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
end
