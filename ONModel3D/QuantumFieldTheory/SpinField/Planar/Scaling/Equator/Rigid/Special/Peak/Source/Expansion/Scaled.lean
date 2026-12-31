module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Interpolation
import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Interpolate at one power of the radius, absorbing the series loss by the choice of degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Real Set

variable {κ p C B D K l b : ℝ} {f u : ℝ → ℝ} {g : ℝ → ℝ → ℝ}

def Estimate (B : ℝ) (f : ℝ → ℝ) :=
  |deriv f 0| ≤ B ∧
    ∀ t : ℝ, |t| ≤ 1/2 → |f t - f 0 - deriv f 0*t| ≤ B*t^2

theorem Estimate.mono (a : Estimate B f) (hb : B ≤ D) : Estimate D f :=
  ⟨a.1.trans hb,fun t ht => (a.2 t ht).trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

theorem Estimate.add (a : Estimate B f) (b : Estimate D u)
    (hf : DifferentiableAt ℝ f 0) (hu : DifferentiableAt ℝ u 0) :
    Estimate (B+D) (fun t => f t+u t) := by
  unfold Estimate
  rw [show deriv (fun t => f t+u t) 0 = deriv f 0+deriv u 0 from deriv_add hf hu]
  refine ⟨(abs_add_le ..).trans (add_le_add a.1 b.1),?_⟩
  intro t ht
  rw [show f t+u t-(f 0+u 0)-(deriv f 0+deriv u 0)*t =
    (f t-f 0-deriv f 0*t)+(u t-u 0-deriv u 0*t) by ring,add_mul B]
  exact (abs_add_le ..).trans (add_le_add (a.2 t ht) (b.2 t ht))

theorem scaled (hκ : 0 < κ) (p : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {b K : ℝ} {f : ℝ → ℝ}, 0 < b → b ≤ 1 → 0 ≤ K →
      Series (K*b^(-p)) f → (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ K*b^κ) →
        Estimate (A*K*b^(κ/2)) f := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((κ+p)/(κ/4))
  let n := m+2
  have hn : 2 ≤ n := by omega
  have h₁ : κ ≤ -p + κ/4*(n:ℝ) := by
    have hs := (div_lt_iff₀ (by positivity : 0 < κ/4)).mp hm
    unfold n
    push_cast
    linarith only [hs,hκ]
  obtain ⟨A,hA,ha⟩ := interpolation hn
  refine ⟨8*A,by linarith only [hA],?_⟩
  intro b K f hb hl hK hf hs
  have hA' := zero_lt_one.trans_le hA

  let h := b^(κ/4)/2
  have hh : 0 < h := by unfold h; positivity
  have hw : h ≤ 1/2 := div_le_div_of_nonneg_right
    (Real.rpow_le_one hb.le hl (by positivity)) (by norm_num)
  have hx : K*b^(-p)*h^n ≤ K*b^κ := by
    calc
      _ ≤ K*b^(-p)*(b^(κ/4))^n := by
        have hh' : h ≤ b^(κ/4) := half_le_self (by positivity)
        gcongr
      _ = K*b^(-p+κ/4*(n:ℝ)) := by
        rw [Real.rpow_add hb,Real.rpow_mul_natCast hb.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hb hl h₁) hK
  let T := A*(K*b^κ + K*b^(-p)*h^n)
  have hm' : T/h^2 ≤ 8*A*K*b^(κ/2) := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hA'.le).trans_eq ?_
    have hprod : b^(κ/2)*(b^(κ/4))^2 = b^κ := by
      rw [sq,← Real.rpow_add hb,← Real.rpow_add hb]
      ring_nf
    unfold h
    linarith only [congrArg (fun u => A*K*u) hprod]
  obtain ⟨hd,he⟩ := ha (K := K*b^(-p)) (E := K*b^κ) hh hw (by positivity) (by positivity) hf hs
  refine ⟨hd.trans ((div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < h^2) ?_).trans hm'),fun t ht => (he t ht).trans
    (mul_le_mul_of_nonneg_right hm' (sq_nonneg _))⟩
  rw [sq]
  exact mul_le_of_le_one_right hh.le (by linarith only [hw])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
