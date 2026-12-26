module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Line

/-! Representing the nonnegative part of the deformation by genuine angular
models, so that Ginibre comparison applies throughout the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram LeeYang
open Stiffness.Slab (act)
open LayerBridge.Capacity (exchange)

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {t : ℝ}

/-- Multiply the field and every edge at x by t. -/
def taper (x : V) (t : ℝ) (ht : 0 ≤ t) : Rotor V E where
  u := R.u
  v := R.v
  J e := if R.u e = x ∨ R.v e = x then t * R.J e else R.J e
  f y := if y = x then t * R.f y else R.f y
  off := R.off
  ferro e := ite_nonneg (mul_nonneg ht (R.ferro e)) (R.ferro e)
  field y := ite_nonneg (mul_nonneg ht (R.field y)) (R.field y)

omit [Fintype V] [Fintype E] in
theorem taper_J (x : V) (ht : 0 ≤ t) (e : E) :
    (R.taper x t ht).J e = R.J e + (t-1) * R.near x e := by
  simp only [taper, near]
  split <;> ring

omit [Fintype V] [Fintype E] in
theorem taper_le (x : V) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (R.taper x t ht).rate ≤ R.rate := by
  intro e
  cases e with
  | inl e =>
    change (R.taper x t ht).J e ≤ R.J e
    rw [taper_J]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht')
      (R.near_nonneg x e))
  | inr y =>
    change (if y = x then t * R.f y else R.f y) ≤ R.f y
    split
    · exact mul_le_of_le_one_left (R.field _) ht'
    · exact le_rfl

theorem taper_read (x : V) (ht : 0 ≤ t) (ht' : t ≤ 1) (p : XY.Charge V) :
    (R.taper x t ht).read p ≤ R.read p := by
  unfold read
  rw [XY.fourier_eq, XY.fourier_eq]
  exact XY.comparison _ (R.taper x t ht).rate_nonneg (R.taper_le x ht ht') _ _ _

omit [Fintype E] in
theorem taper_probe (x : V) (ht : 0 ≤ t) :
    (R.taper x t ht).probe = R.signal x (t-1) := by
  funext σ
  have he (y : V) : (R.taper x t ht).f y * X y σ =
      R.f y * X y σ + if y = x then (t-1) * (R.f y * X y σ) else 0 := by
    simp only [taper]
    split <;> ring
  change ∑ y, (R.taper x t ht).f y * X y σ =
    (∑ y, R.f y * X y σ) + (t-1) * (R.f x * X x σ)
  simp [he, Finset.sum_add_distrib]

theorem taper_spin (x : V) (ht : 0 ≤ t) :
    (R.taper x t ht).spin = R.line x (t-1) := by
  funext σ
  change (∑ e, (R.taper x t ht).J e * bond (R.u e) (R.v e) σ) + (R.taper x t ht).probe σ =
    ((∑ e, R.J e * bond (R.u e) (R.v e) σ) + R.probe σ) + (t-1) * R.slope x σ
  rw [taper_probe]
  simp only [taper_J, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, signal, slope]
  ring

theorem amount_taper (x : V) (ht : 0 ≤ t) :
    R.amount x (t-1) = (R.taper x t ht).total := by
  rw [amount_eq, total_probe, taper_probe, taper_spin]

theorem amount_zero (x : V) : R.amount x 0 = R.total := by
  have he : R.taper x 1 zero_le_one = R := by simp [taper]
  have h := R.amount_taper x zero_le_one
  rwa [sub_self, he] at h

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
