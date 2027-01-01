module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! One exponential price covers all intermediate comparisons, the
full-angle hit and the two reference comparison losses. Constants
are chosen before the number of unpriced generations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Scene (BasePrice)
open Real (exp)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ θ ε A b c : ℝ}

structure Charge (ν : ProbabilityMeasure (SpinConfiguration 2)) (δ : ℝ)
    (R : ℕ) (θ ε : ℝ) where
  t : ℕ
  lower : 16 ≤ t
  upper : 4*t ≤ R
  positive : 0 < θ
  error : 0 < ε
  raw : ∃ δ₀ A c, BasePrice ν δ₀ A c ∧ δ ≤ δ₀ ∧
    8/θ*(A*(1+(t:ℝ))^2*exp (-(c*t))) ≤ ε
  grade : ∃ δ₀ A c, Joining.Seed.Grade.Price ν δ₀ A c ∧ 0 < A ∧ δ ≤ δ₀ ∧
    8/θ*(A*(1+(t:ℝ))^2*exp (-(c*t))) ≤ ε ∧
    4*(A*(1+(t:ℝ))^2*exp (-(c*t))) ≤ ε

theorem read_price (hA : 0 < A) (hb : 0 < b) (hc : 10*b ≤ c) :
    ∀ᶠ R : ℕ in atTop, let t := ((R/4:ℕ):ℝ); 8/theta R*(A*(1+t)^2*exp (-(c*t))) ≤ exp (-(b*R)) ∧
        4*(A*(1+t)^2*exp (-(c*t))) ≤ exp (-(b*R)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (stretch zero_lt_one hb (32*A) 32),eventually_ge_atTop 20] with R hr hR
  rw [Real.rpow_one] at hr
  let t := ((R/4:ℕ):ℝ)
  have ht : (R:ℝ) ≤ 5*t := by unfold t; exact_mod_cast (by omega : R ≤ 5*(R/4))
  have hu : t ≤ R := by unfold t; exact_mod_cast Nat.div_le_self R 4
  have hp : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hv : 0 ≤ t := Nat.cast_nonneg _
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1+t)
    (by linarith only [hu,hp] : 1+t ≤ 2*R) 2
  have he : exp (-(c*t)) ≤ exp (-(b*R)) * exp (-(b*R)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc hv,mul_le_mul_of_nonneg_left ht hb.le]
  have hθ : 8/theta R = 8*(R:ℝ)^30 := by rw [theta,one_div,div_inv_eq_mul]
  have hh : 8/theta R*(A*(1+t)^2*exp (-(c*t))) ≤ exp (-(b*R)) := by
    rw [hθ]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hs hA.le) he (Real.exp_pos _).le
        (by positivity)) (by positivity)) ?_
    refine le_trans ?_ (mul_le_of_le_one_left (Real.exp_pos _).le hr)
    exact le_of_eq (by ring)
  refine ⟨hh,le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh⟩
  rw [hθ]
  linarith only [one_le_pow₀ (n := 30) hp]

theorem charge (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ b : ℝ, 0 < δ₀ ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ δ ≤ δ₀,
      Nonempty (Charge ν δ R (theta R) (exp (-(b*R)))) := by
  obtain ⟨δ₁,A,c,hδ,hA,hc,hg⟩ := Joining.Seed.Grade.uniform hν
  obtain ⟨δ₂,B,d,hη,hB,hd,hr⟩ := Scene.base_price hν
  let b := min c d/10
  have hb : 0 < b := div_pos (lt_min hc hd) (by norm_num)
  refine ⟨min δ₁ δ₂,b,lt_min hδ hη,hb,?_⟩
  have he : 10*b ≤ min c d := by unfold b; linarith
  filter_upwards [read_price hA hb (he.trans (min_le_left _ _)),
    read_price hB hb (he.trans (min_le_right _ _)),eventually_ge_atTop 100] with R hg' hr' hR
  intro δ hu
  have h : 0 < R := by omega
  exact ⟨⟨R/4,by omega,by omega,by unfold theta; positivity,Real.exp_pos _,
    ⟨δ₂,B,d,hr,hu.trans (min_le_right _ _),hr'.1⟩,
    ⟨δ₁,A,c,hg,hA,hu.trans (min_le_left _ _),hg'⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
