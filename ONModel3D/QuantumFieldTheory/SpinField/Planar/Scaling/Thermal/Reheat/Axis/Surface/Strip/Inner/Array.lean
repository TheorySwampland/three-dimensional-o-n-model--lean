module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Array.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fold eight thermal angular readings into the Gram trace and
apply the three sampling estimates to control the inner operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Inner (Family Slot gram_trace)
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable (β : Length.Band) {n : ℕ} (F : Family n) (T d : ℕ+) (h : ℕ)

/-- Read an insertion in the forward half of the periodic path or in its
conjugated reflected half. -/
def leg (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) (i : Chess.Slot) (j : ℤ) : ℂ :=
  if i.1 = 0 then insertion β F T d h (fun j => x j.val) i.2 j
  else star (insertion β F T d h (fun j => x (-1-j.val)) i.2 j)

/-- The pressure normalized, unfiltered periodic reading. -/
def cell (u : Chess.Slot → ℤ) : ℂ :=
  (Real.exp (-(T.val : ℝ)*(2*d.val)*(2*(h+1))*Strip.Flat.pressure β) : ℂ) *
    Light.Slab.Plate.total (Strip.Flat.layer β n T (2*d)) (fun x => ∏ i : Chess.Slot, leg β F T d h x i (u i))

private theorem leg_product (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) :
    (∏ i : Chess.Slot, F.filter i (leg β F T d h x i)) =
      value β F T d h (fun j => x j.val) * star (value β F T d h (fun j => x (-1-j.val))) := by
  rw [Fintype.prod_prod_type]
  let A (i : ZMod 2) := ∏ s : Slot, F.filter (i,s) (leg β F T d h x (i,s))
  change (∏ i, A i) = _
  rw [← Equiv.prod_comp (ZMod.finEquiv 2).toEquiv A, Fin.prod_univ_two]
  change A 0 * A 1 = _
  have hzero (s : Slot) : leg β F T d h x (0,s) =
      insertion β F T d h (fun j => x j.val) s := by
    funext j
    simp [leg]
  have hone (s : Slot) : leg β F T d h x (1,s) =
      fun j => star (insertion β F T d h (fun j => x (-1-j.val)) s j) := by
    funext j
    simp [leg]
  simp [A, Equator.Loop.Time.Light.Slab.Inner.Family.filter, hzero, hone, value, star_prod]

variable {J : Type*} [Fintype J]

/-- The independent time filters of the normalized periodic cell reconstruct
the Gram trace of the inner operator. -/
theorem cell_fold (G : Matrix J (Flat.Layer n T (2*d)) ℂ) (hG : Gᴴ*G = Strip.Flat.layer β n T (2*d)) :
    functionalSampleMap (fun i : Fin 7 => F.filter (Chess.slot i.succ))
      (fun a => F.filter (Chess.slot 0) (fun j =>
        cell β F T d h ((Fin.cons j a : Fin 8 → ℤ) ∘ Chess.slot.symm))) =
      (Real.exp (-(T.val : ℝ)*(2*d.val)*(2*(h+1))*Strip.Flat.pressure β) : ℂ) *
        (operator β F T d h G * (operator β F T d h G)ᴴ).trace := by
  let K := Strip.Flat.layer β n T (2*d)
  let α : ℂ := Real.exp (-(T.val : ℝ)*(2*d.val)*(2*(h+1))*Strip.Flat.pressure β)
  let P (i : Fin 8) := F.filter (Chess.slot i)
  let W (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) := α * ∏ j, K (x j) (x (j+1))
  let L (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) (i : Fin 8) :=
    leg β F T d h x (Chess.slot i)
  have hcell (a : Fin 7 → ℤ) (j : ℤ) :
      cell β F T d h ((Fin.cons j a : Fin 8 → ℤ) ∘ Chess.slot.symm) =
        ∑ x, W x * ∏ i, L x i ((Fin.cons j a : Fin 8 → ℤ) i) := by
    rw [cell, Light.Slab.Plate.total, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc]
    apply congrArg (W x * ·)
    symm
    refine Fintype.prod_equiv Chess.slot _ _ fun i => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply, L]
  change functionalSampleMap (fun i : Fin 7 => P i.succ)
    (fun a => P 0 (fun j => cell β F T d h ((Fin.cons j a : Fin 8 → ℤ) ∘ Chess.slot.symm))) =
      α * (operator β F T d h G * (operator β F T d h G)ᴴ).trace
  simp_rw [hcell]
  rw [functional_sampled_sum P W L]
  have hne (x y : Flat.Layer n T (2*d)) : K x y ≠ 0 :=
    Kernel.complexTransfer_ne_zero (β : ℝ) (Angular.canonical n) _ _ x y
  have hg := gram_trace K (Strip.Flat.layer_pos β n T (2*d)).isHermitian hne G hG h (value β F T d h)
  change (operator β F T d h G * (operator β F T d h G)ᴴ).trace =
    ∑ x : ZMod (2*(h+1)) → Flat.Layer n T (2*d), (∏ j, K (x j) (x (j+1))) *
      (value β F T d h (fun j => x j.val) * star (value β F T d h (fun j => x (-1-j.val)))) at hg
  rw [hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (∏ i, P i (L x i)) = ∏ i : Chess.Slot, F.filter i (leg β F T d h x i) :=
    Fintype.prod_equiv Chess.slot _ _ fun _ => rfl
  rw [he, leg_product β F]
  exact mul_assoc _ _ _

variable [DecidableEq J]

/-- Analytic sampling of the normalized Gram trace bounds the norm of the
operator on the open inner cylinder. -/
theorem bound_of_samples (G : Matrix J (Flat.Layer n T (2*d)) ℂ) (hG : Gᴴ*G = Strip.Flat.layer β n T (2*d))
    {m H : ℕ} (hm : 0 < m) (hc : ∀ i, Cancellation m H (F.weight i))
    (Faux : (Fin 7 → ℤ) → ℤ → ℤ → ℤ → ℂ)
    (hx : ∀ a, Inside m a → ∀ j : ℤ, j.natAbs ≤ 100*m →
      Samples (2*m) (Real.exp m) fraction (fun k => Faux a k 0 j))
    (hy : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) (Real.exp m) fraction (fun l => Faux a k l j))
    (ht : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ l : ℕ, m ≤ l → l ≤ 2*m →
        Samples (100*m) (Real.exp m) (Real.exp (-(4000*(H : ℝ)))) (Faux a k l))
    (h0 : ∀ a j, Faux a 0 0 j = cell β F T d h ((Fin.cons j a : Fin 8 → ℤ) ∘ Chess.slot.symm)) :
    ‖operator β F T d h G‖ ≤ Real.exp ((h+1:ℝ)*(T.val*(2*(d.val:ℝ)*Strip.Flat.pressure β))-600*m) := by
  have hs := Cancellation.array_decay (fun i => F.filter (Chess.slot i)) (H := fun _ => H)
    (fun i => F.filter_cancellation hc (Chess.slot i)) hm Faux hx hy ht
  have hf (a : Fin 7 → ℤ) : Faux a 0 0 = fun j =>
      cell β F T d h ((Fin.cons j a : Fin 8 → ℤ) ∘ Chess.slot.symm) := funext (h0 a)
  simp_rw [hf] at hs
  rw [cell_fold β F T d h G hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hs
  let V : ℝ := (h+1:ℝ)*(T.val*(2*(d.val:ℝ)*Strip.Flat.pressure β))
  have hV : -(T.val : ℝ)*(2*d.val)*(2*(h+1))*Strip.Flat.pressure β = -2*V := by
    dsimp only [V]
    ring
  rw [hV] at hs
  let A := operator β F T d h G
  have ht' := Spectrum.trace_pow_lower (posSemidef_self_mul_conjTranspose A)
    (show 0 < (1 : ℕ) by decide)
  simp only [pow_one] at ht'
  have hgram : ‖A*Aᴴ‖ = ‖A‖^2 := by
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, pow_two] using
      l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [hgram] at ht'
  have ha : ‖A‖^2 ≤ ‖(A*Aᴴ).trace‖ := ht'.trans (Complex.re_le_norm _)
  have hb := (mul_le_mul_of_nonneg_left ha (Real.exp_pos (-2*V)).le).trans hs
  have hsq : ‖A‖^2 ≤ (Real.exp (V-600*m))^2 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-2*V))
    refine hb.trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.exp_pos _).le hsq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner
end
