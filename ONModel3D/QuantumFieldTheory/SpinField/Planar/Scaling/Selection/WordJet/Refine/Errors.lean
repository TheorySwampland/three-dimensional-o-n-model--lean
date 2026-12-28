module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Family
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four separate error tests at one refinement. All tests are on a
single leg. The history shift and the common-ring calibration are
measured directly, and the two ring changes use exterior projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Step

open Finset PowerSeries Filter Real
open scoped Classical

variable {u : Step} {k j : ℕ} {B c δ K : ℝ}

/-- The exterior record may vary with the changed leg. -/
def Tower (u : Step) (k : ℕ) (f g : u.Ω → u.I → Direction) (δ : ℝ) : Prop :=
  ∃ (Y : Type) (key : u.I → u.Ω → Y),
    (∀ i ∈ u.legs, ∀ x ∈ u.atoms, ∀ y ∈ u.atoms, key i x = key i y →
      ∀ j ∈ u.legs.erase i, f x j = f y j ∧ g x j = g y j) ∧
    ∀ i ∈ u.legs, ∑ x ∈ u.atoms, u.q x *
      testNorm k 1 (project u.atoms u.q (key i) (fun y => u.after y * (f y i - g y i)) x)^4 ≤ δ^4

structure Errors (u : Step) (k : ℕ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  density : ∑ x ∈ u.atoms, u.q x * testNorm k 1 (u.before x - u.after x)^4 ≤ δ^4
  start : ∀ i ∈ u.legs, ∑ x ∈ u.atoms, u.q x *
    testNorm k 1 (u.before x * (u.parent x i - u.changed x i))^4 ≤ δ^4
  first : u.Tower k u.changed u.outer δ
  aligned : ∀ i ∈ u.legs, ∑ x ∈ u.atoms, u.q x *
    testNorm k 1 (u.after x * (u.outer x i - u.inner x i))^4 ≤ δ^4
  last : u.Tower k u.inner u.child δ

theorem Tower.control {W : ℝ} {f g : u.Ω → u.I → Direction}
    (h : u.Tower k f g δ) (hd : 0 ≤ δ)
    (hm : ∀ T ⊆ u.legs, Control u.atoms u.q k u.legs (mix T f g) (u.total k) B W) :
    Adjacent u.atoms u.q k u.legs u.after u.after f g (u.total k) B W δ := by
  obtain ⟨Y, key, ho, hp⟩ := h
  refine adjacent_of_projection key hd hm ?_ ho hp
  simpa using (show (0:ℝ) ≤ δ^4 from by positivity)

theorem Family.valid (h : u.Family k B K) (he : u.Errors k δ)
    (hd : δ ≤ exp (-4*c*j))
    (hc : ((u.legs.card+1:ℝ) * 5 * (k+1:ℝ))^(4*k+1) * K ≤ exp (2*c*j)^4) :
    u.Valid k j B c := by
  have hg := h.control (exp_pos _).le hc
  refine ⟨u.total k, exp (2*c*j), δ, hd, le_rfl, ?_,
    he.first.control he.nonneg (hg 1),
    adjacent_of_calibration he.nonneg (hg 2) he.aligned,
    he.last.control he.nonneg (hg 3)⟩
  exact ⟨he.nonneg, hg 0, he.density, fun _ _ i hi _ => direct (he.start i hi)⟩

/-- The threshold depends on the coefficient order and the available
rate, but is uniform over all lengths up to the depth. -/
theorem valid_eventually (k : ℕ) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, ∀ u : Step, u.legs.card ≤ j →
      u.Family k B (exp (c*j)) → u.Errors k (exp (-4*c*j)) → u.Valid k j B c := by
  let K := (10 * (k+1:ℝ))^(4*k+1)
  have hk : 0 < K := by unfold K; positivity
  have ht := (isLittleO_pow_exp_pos_mul_atTop (4*k+1) hc).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.bound (inv_pos.mpr hk)] with j hj ht' u hu hf he
  refine hf.valid he le_rfl ?_
  have hsize : (u.legs.card + 1 : ℝ) * 5 * (k+1:ℝ) ≤ j * (10 * (k+1:ℝ)) := by
    have h₁ : (u.legs.card : ℝ) ≤ j := by exact_mod_cast hu
    have h₂ : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [← mul_assoc (j:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁, h₂]) (by positivity)
  rw [Function.comp_apply, Function.comp_apply,
    Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (by positivity : 0 ≤ (j:ℝ)^(4*k+1))]
    at ht'
  have hsmall := (pow_le_pow_left₀ (by positivity) hsize (4*k+1)).trans
    (by rw [mul_pow, mul_comm]; exact (le_inv_mul_iff₀ hk).mp ht' :
      ((j:ℝ)*(10*(k+1:ℝ)))^(4*k+1) ≤ exp (c*j))
  refine (mul_le_mul_of_nonneg_right hsmall (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_natCast_mul, exp_le_exp]
  push_cast
  linarith only [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Step
