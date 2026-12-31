module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path.Direction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose a power of R large enough for the partition comparison
and for positivity at both ends of the real segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one cut_smooth cut_compact PositiveSource)
open Expansion (affine)
open scoped Topology Classical

namespace Centered

variable {d L R D t : ℝ} {n k : ℕ} {x y : Point 2}

theorem enough (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ D*(48*R^2)^n * (6*(48*R^2)^2) ≤ R^(2*n+5) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (D*48^n*13824)] with R hr hR
  refine ⟨hr,?_⟩
  rw [pow_add,mul_pow,← pow_mul]
  have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ R^(2*n)*R^4 by positivity)
  convert h using 1 <;> ring

theorem budget (hd : d ∈ Icc 2 3) (hL : 0 < L) (hR : 1 ≤ R)
    (hD : 1 ≤ D) (hc : D*(48*R^2)^n * (6*(48*R^2)^2) ≤ R^k)
    (x : Point 2) :
    0 ≤ direction d L R k x ∧ direction d L R k x ≤ base R x ∧
      D*(48*R^2)^n * direction d L R k x ≤ 1 := by
  have hp := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hD
  have hm : base R x ∈ Icc (0:ℝ) 1 := cut_mem _ _
  have he : 1 ≤ D*(48*R^2)^n := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (by nlinarith only [hR]))
  have hz := drop_nonneg hd L x
  have h₀ : 0 ≤ direction d L R k x := mul_nonneg hm.1 (by positivity)
  refine ⟨h₀,?_⟩
  by_cases hx : 48*R^2 ≤ ‖x‖
  · have hb : base R x = 0 := cut_zero (by positivity) (by linarith)
    simp [direction,hb]
  have hu : 2*drop d L x ≤ 6*(48*R^2)^2 := by
    linarith only [drop_le hd hL x,pow_le_pow_left₀ (norm_nonneg x) (le_of_not_ge hx) 2]
  have hv : D*(48*R^2)^n * (2*drop d L x / R^k) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hc
  exact ⟨mul_le_of_le_one_right hm.1
    ((le_mul_of_one_le_left (by positivity) he).trans hv),
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hm.2)
      (by positivity)).trans hv⟩

theorem bounded {f g : Point 2 → ℝ} (hf : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (hg : ∀ x, g x ∈ Icc 0 (f x)) (ht : |t| ≤ 1) (x : Point 2) :
    affine f g t x ∈ Icc 0 ceiling := by
  have h := abs_le.mp ht
  have h₁ := mul_le_mul_of_nonneg_right h.1 (hg x).1
  have h₂ := mul_le_mul_of_nonneg_right h.2 (hg x).1
  change 0 ≤ f x + t*g x ∧ f x + t*g x ≤ exp 10
  constructor <;> linarith only [h₁,h₂,(hg x).2,(hf x).2,add_one_le_exp (10:ℝ)]

theorem complete (hL : 0 < L) (hR : 0 < R) (d : ℝ) (k : ℕ) (x : Point 2) :
    affine (base R) (direction d L R k) ((-(R^k/L^2))/2) x = base R x * density d L 0 x := by
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,direction,drop]
  field_simp
  ring

end Centered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
