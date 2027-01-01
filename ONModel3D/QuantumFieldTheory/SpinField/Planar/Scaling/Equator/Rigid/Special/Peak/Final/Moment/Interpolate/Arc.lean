module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Square
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided perturbations of size r retain any fixed power strictly below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open Source.Expansion (Series)
open scoped Topology

namespace Interpolate

variable {C D K p q h t ε : ℝ} {f u : ℝ → ℝ}


def Controlled (C p : ℝ) (f : ℝ → ℝ) :=
  ∀ r ∈ Ioc (0:ℝ) 1, ∃ g : ℝ → ℝ, Series (C*r^(-p)) g ∧
    ∀ t ∈ Icc (0:ℝ) (1/2), |g t-f t| ≤ C*r

def Increment (B : ℝ) (g : ℝ → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) (1/4), |g t-g 0| ≤ B*t

theorem Increment.mono (h : Increment C f) (hc : C ≤ D) : Increment D f :=
  fun _ ht => (h _ ht).trans (mul_le_mul_of_nonneg_right hc ht.1)

theorem Increment.add (h : Increment C f) (hu : Increment D (fun t => u t-f t)) :
    Increment (C+D) u := by
  intro t ht
  have hi := hu _ ht
  dsimp only at hi
  rw [sub_sub_sub_comm] at hi
  rw [add_mul]
  calc
    _ = |((u t-u 0) - (f t-f 0)) + (f t-f 0)| := by rw [sub_add_cancel]
    _ ≤ D*t+C*t := (abs_add_le ..).trans (add_le_add hi (h _ ht))
    _ = _ := add_comm ..

theorem single (p : ℝ) (hε : 0 < ε) :
    ∃ A ≥ (1:ℝ), ∀ {K r : ℝ} {f : ℝ → ℝ}, 0 ≤ K → r ∈ Ioc (0:ℝ) 1 →
      Series (K*r^(-p)) f → (∀ t ∈ Icc (0:ℝ) (1/2), |f t| ≤ K*r) →
      Increment (A*K*r^(1-ε)) f := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+p)/(ε/2))
  let n := m+2
  have hn : 2 ≤ n := by omega
  have hc : 1 ≤ -p+ε/2*(n:ℝ) := by
    have hh := (div_lt_iff₀ (half_pos hε)).mp hm
    unfold n
    push_cast
    linarith only [hh,hε]
  obtain ⟨A,hA,ha⟩ := Source.Tail.forward hn
  refine ⟨4*A,by linarith only [hA],?_⟩
  intro K r f hK hr hf he
  let h := r^(ε/2)/2
  have hp := hr.1
  have hh : h ∈ Ioc (0:ℝ) (1/2) :=
    ⟨by unfold h; positivity,div_le_div_of_nonneg_right
      (rpow_le_one hp.le hr.2 (half_pos hε).le) zero_le_two⟩
  have hb : K*r^(-p)*h^n ≤ K*r := by
    calc
      _ ≤ K*r^(-p)*(r^(ε/2))^n := by
        have ht : h ≤ r^(ε/2) := half_le_self (by positivity)
        gcongr
      _ = K*r^(-p+ε/2*(n:ℝ)) := by rw [rpow_add hp,rpow_mul_natCast hp.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((rpow_le_rpow_of_exponent_ge hp hr.2 hc).trans_eq (rpow_one r)) hK
  have hl : 0 ≤ K*r := mul_nonneg hK hp.le
  intro t ht
  have hi := ha hh hl le_rfl hb hl hf (Y := f)
    (fun x hx => ⟨by simp,he x hx⟩) _ ht
  refine hi.trans_eq ?_
  have he' : (r^(ε/2))^2 = r^ε := by rw [sq,← rpow_add hp,add_halves]
  unfold h
  rw [div_pow,he',rpow_sub hp,rpow_one]
  ring

end Interpolate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
