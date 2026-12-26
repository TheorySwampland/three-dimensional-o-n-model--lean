module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Rotation
import Mathlib.Tactic

/-! The two sign coordinates of the rotated exterior are Ising models.
In one of them, compare insertion of the pendant to insertion of its local
field at the neighbouring vertex. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open Large.Sign (unit flip flip_hidden flip_other average Blind)
open Moderate.Site (abs_spin_le sinh_sandwich cosh_le_exp_one continuous_spin)

private theorem hyperbolic {r u z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hz : |z| ≤ 1) :
    r * z ^ 2 ≤ Real.cosh (u * z) * (z * Real.sinh (r * z)) ∧
      Real.cosh (u * z) * (z * Real.sinh (r * z)) ≤ Real.exp 2 * (r * z ^ 2) := by
  obtain ⟨h1, h2⟩ := sinh_sandwich hr hr1 hz
  have h0 := (mul_nonneg hr (sq_nonneg _)).trans h1
  refine ⟨h1.trans (le_mul_of_one_le_left h0 (Real.one_le_cosh _)), ?_⟩
  have ha : |u * z| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hu]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hz
  refine (mul_le_mul (cosh_le_exp_one ha) h2 h0 (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  norm_num

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

def axis (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (τ : I → Spin N) : ℝ :=
  ∑ e, J e * ((τ (u e)).val a * (τ (v e)).val a) + ∑ i, h i * (τ i).val a

def sourceTerm (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (x : I) (r : ℝ)
    (τ : I → Spin N) : ℝ :=
  Real.exp (axis a u v J h τ) * ((τ x).val a + r)

def response (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (x : I) (r z : ℝ)
    (τ : I → Spin N) : ℝ :=
  Real.exp (axis a u v J h τ) * (z * Real.sinh (((τ x).val a + r) * z))

theorem continuous_axis (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) :
    Continuous (axis a u v J h) := by
  have hc (i : I) : Continuous (fun τ : I → Spin N => (τ i).val a) :=
    (continuous_spin a).comp (continuous_apply i)
  exact (continuous_finsetSum _ fun e _ =>
    continuous_const.mul ((hc (u e)).mul (hc (v e)))).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i))

theorem continuous_sourceTerm (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ)
    (x : I) (r : ℝ) : Continuous (sourceTerm a u v J h x r) :=
  (continuous_axis a u v J h).rexp.mul
    (((continuous_spin a).comp (continuous_apply x)).add continuous_const)

theorem continuous_response (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ)
    (x : I) (r z : ℝ) : Continuous (response a u v J h x r z) :=
  (continuous_axis a u v J h).rexp.mul
    (continuous_const.mul (Real.continuous_sinh.comp ((((continuous_spin a).comp
      (continuous_apply x)).add continuous_const).mul continuous_const)))

theorem axis_other (hab : a ≠ b) (ε : I → ℤˣ) (τ : I → Spin N) :
    axis a u v J h (flip b ε τ) = axis a u v J h τ := by
  simp only [axis, flip_other _ _ _ hab]

theorem response_blind (hab : a ≠ b) (u v : E → I) (J : E → ℝ) (h : I → ℝ)
    (x : I) (r z : ℝ) : Blind b (response a u v J h x r z) := by
  intro ε τ
  rw [response, response, axis_other hab, flip_other _ _ _ hab]

variable [DecidableEq I]

private theorem unsigned (a : Fin N) (u v : E → I) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (x : I) (τ : I → Spin N) (hτ : ∀ i, 0 ≤ (τ i).val a) :
    0 ≤ ∑ ε : I → ℤˣ, unit (ε x) * Real.exp (axis a u v J h (flip a ε τ)) := by
  have ht := Large.Radial.sum_sign_nonneg (u := u) (v := v)
    (fun e => mul_nonneg (hJ e) (mul_nonneg (hτ (u e)) (hτ (v e))))
    (fun i => mul_nonneg (hh i) (hτ i)) x
  refine ht.trans_eq (Finset.sum_congr rfl fun ε _ => ?_)
  simp only [axis, flip_hidden]
  congr 2
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

private theorem response_positive (a : Fin N) (u v : E → I) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (x : I) {r z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : |z| ≤ 1) (τ : I → Spin N) (hτ : ∀ i, 0 ≤ (τ i).val a) :
    let L := average a (sourceTerm a u v J h x r) τ
    let M := average a (response a u v J h x r z) τ
    0 ≤ L ∧ L * z ^ 2 ≤ M ∧ M ≤ Real.exp 2 * (L * z ^ 2) := by
  let C := (Fintype.card (I → ℤˣ) : ℝ)⁻¹
  let W (ε : I → ℤˣ) := Real.exp (axis a u v J h (flip a ε τ))
  let U := C * ∑ ε, W ε
  let B := C * ∑ ε, unit (ε x) * W ε
  let y := (τ x).val a
  have hC : 0 ≤ C := inv_nonneg.mpr Large.Sign.card_pos.le
  have hU : 0 ≤ U := mul_nonneg hC (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hB : 0 ≤ B := mul_nonneg hC (unsigned a u v hJ hh x τ hτ)
  have hy : 0 ≤ y := hτ x
  have hy1 : y ≤ 1 := (le_abs_self _).trans (abs_spin_le _ _)
  have he : average a (sourceTerm a u v J h x r) τ = U * r + B * y := by
    simp only [Large.Sign.average, sourceTerm, U, B, W, C, y, flip_hidden,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hm : average a (response a u v J h x r z) τ =
      U * (Real.cosh (y * z) * (z * Real.sinh (r * z))) +
        B * (Real.cosh (r * z) * (z * Real.sinh (y * z))) := by
    simp only [Large.Sign.average, response, U, B, W, C, y, flip_hidden,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [add_mul, Real.sinh_add, mul_assoc (unit _), Moderate.Site.sinh_unit]
    rcases Large.Sign.unit_eq (ε x) with h | h <;> rw [h] <;> simp only [neg_one_mul,
      one_mul, Real.cosh_neg] <;> ring
  dsimp only
  rw [he, hm, add_mul, mul_assoc U r, mul_assoc B y]
  have ha := hyperbolic hr hr1 hy hy1 hz
  have hb := hyperbolic hy hy1 hr hr1 hz
  refine ⟨add_nonneg (mul_nonneg hU hr) (mul_nonneg hB hy),
    add_le_add (mul_le_mul_of_nonneg_left ha.1 hU) (mul_le_mul_of_nonneg_left hb.1 hB), ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left ha.2 hU)
    (mul_le_mul_of_nonneg_left hb.2 hB)).trans_eq ?_
  ring

theorem response_bounds (a : Fin N) (u v : E → I) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (x : I) {r z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : |z| ≤ 1) (τ : I → Spin N) :
    let L := average a (sourceTerm a u v J h x r) τ
    let M := average a (response a u v J h x r z) τ
    0 ≤ L ∧ L * z ^ 2 ≤ M ∧ M ≤ Real.exp 2 * (L * z ^ 2) := by
  let δ : I → ℤˣ := fun i => if 0 ≤ (τ i).val a then 1 else -1
  have hδ (i) : 0 ≤ (flip a δ τ i).val a := by
    by_cases hi : 0 ≤ (τ i).val a
    · simp [δ, hi]
    · simp [δ, hi, unit, (not_le.mp hi).le]
  have hb := response_positive a u v hJ hh x hr hr1 hz _ hδ
  dsimp only at hb
  rwa [Large.Sign.blind_average _ δ, Large.Sign.blind_average _ δ] at hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
