module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Record an explicit exponential loss before choosing the interpolation order.
The partition function is divided out separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Source.Expansion
open Real Filter Finset
open scoped Topology

variable {K B r t h E : ℝ} {n : ℕ} {f g : ℝ → ℝ}
variable {X a b M : ℝ} {i j k : ℕ}

structure Power (X : ℝ) (i : ℕ) (a : ℝ) : Prop where
  large : 2000 ≤ X
  nonneg : 0 ≤ a
  bound : a ≤ X^i

namespace Power

theorem one (h : Power X i a) : 1 ≤ X := by linarith only [h.large]

theorem base (h : 2000 ≤ X) (ha : 0 ≤ a) (hb : a ≤ X) : Power X 1 a :=
  ⟨h,ha,by simpa only [pow_one] using hb⟩

theorem const (h : 2000 ≤ X) (ha : 0 ≤ a) (hb : a ≤ 2000) : Power X 1 a :=
  base h ha (hb.trans h)

theorem weaken (h : Power X i a) (hi : i ≤ j) : Power X j a :=
  ⟨h.large,h.nonneg,h.bound.trans (pow_le_pow_right₀ h.one hi)⟩

theorem mono (h : Power X i a) (hb : 0 ≤ b) (hl : b ≤ a) : Power X i b :=
  ⟨h.large,hb,hl.trans h.bound⟩

theorem add (h : Power X i a) (u : Power X j b) : Power X (max i j + 1) (a+b) := by
  have hp := zero_le_one.trans h.one
  refine ⟨h.large,add_nonneg h.nonneg u.nonneg,?_⟩
  rw [pow_succ]
  refine (add_le_add (h.weaken (le_max_left i j)).bound
    (u.weaken (le_max_right i j)).bound).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.large]) (by positivity)

theorem mul (h : Power X i a) (u : Power X j b) : Power X (i+j) (a*b) :=
  ⟨h.large,mul_nonneg h.nonneg u.nonneg,by
    rw [pow_add]
    exact mul_le_mul h.bound u.bound u.nonneg (h.nonneg.trans h.bound)⟩

theorem pow (h : Power X i a) (k : ℕ) : Power X (i*k) (a^k) :=
  ⟨h.large,pow_nonneg h.nonneg _,by
    rw [pow_mul]
    exact pow_le_pow_left₀ h.nonneg h.bound k⟩

theorem twice (h : Power X i a) : Power X (1+i) (2*a) :=
  (const h.large (by norm_num) (by norm_num)).mul h

theorem jet (h : Power X i a) (u : Jet n a f) : Jet n (X^i) f :=
  u.mono h.bound

end Power

theorem Jet.multiply (hx : 2000 ≤ X) (u : Jet n (X^i) f) (v : Jet n (X^j) g) :
    Jet n (X^(1+i+j)) (fun t => f (t/2)*g (t/2)) := by
  have hp : 0 ≤ X := by linarith only [hx]
  refine (u.product v).mono ?_
  rw [pow_add,pow_add,pow_one]
  gcongr
  linarith only [hx]

theorem Jet.minus (hx : 2000 ≤ X) (u : Jet n (X^i) f) (v : Jet n (X^j) g) :
    Jet n (X^(max i j+1)) (fun t => f t-g t) :=
  ((Power.mk hx u.nonneg le_rfl).add (Power.mk hx v.nonneg le_rfl)).jet (u.sub v)

theorem Jet.normalize (u : Jet n (K*M) f) (hM : 0 < M) :
    Jet n K (fun t => f t/M) := by
  refine ((u.scale M⁻¹).mono ?_).congr fun t _ => by ring
  rw [abs_of_pos (inv_pos.mpr hM)]
  exact le_of_eq (by field_simp)

theorem Jet.divide (u : Jet n K f) (hM : 0 < M) (he : K = B*M) :
    Jet n B (fun t => f t/M) := Jet.normalize (he ▸ u) hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
