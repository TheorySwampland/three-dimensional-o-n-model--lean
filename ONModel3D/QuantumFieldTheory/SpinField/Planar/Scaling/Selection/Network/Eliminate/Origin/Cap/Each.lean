module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Area

/-! The cap and all its stress insertions may be charged
at their own local prediction scales. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Thermal.Exclusion.Delete.Exterior
open Stress.Fixed (Observable prediction)
open Stress.Fixed.Gap.Infinity (product_price)

theorem price {s : Shell.Slots} {r R : ℕ} {X : Observable} {C U M : ℝ}
    (w : Motion.Front (Packing.sites s).card r X) (hC : 0 < C) (hc : Motion.WallCost C)
    (hR : 2 ≤ R) (hi : w.inside R) (hU : 0 ≤ U) (hx : prediction X r ≤ U)
    (hw : Motion.Prices (Packing.sites s) M
      (fun i : Fin (Packing.sites s).card => prediction (w.read i.succ) (w.radius i.succ))) :
    prediction w.total R ≤ Packing.density (C * M) s * (C * U) := by
  have h := product_price w.apart
    (fun i => (by decide : 0 < 2).trans_le (w.steps i))
    ((by decide : 0 < 2).trans_le hR) hi hC (fun i => hc _ (w.steps i)) w.finite w.localize
  change prediction w.total R ≤ _ at h
  rw [Fin.prod_univ_succ, w.near, w.size] at h
  have hn (i : Fin ((Packing.sites s).card + 1)) :=
    Motion.prediction_nonneg (w.finite i) (w.radius i)
  have hprod := hw.product (fun i => hn i.succ)
  refine h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hx hprod (Finset.prod_nonneg fun i _ => hn i.succ) hU)
    (pow_nonneg hC.le _)).trans_eq ?_)
  rw [Packing.density, pow_succ, mul_pow]
  ring

/-- If the physical radius of each probe is at least the packing radius
divided by `K`, the conversion costs at most `K^3` per probe. -/
theorem prices_of_radii {E : Type*} [NormedAddCommGroup E] {S : Finset E} {n : ℕ}
    {f : Fin n → ℝ} (e : Fin n ≃ ↥S) {ℓ : ↥S → ℝ} {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 < K)
    (hℓ : ∀ x : ↥S, Packing.radius S x.val ≤ K * ℓ x)
    (hf : ∀ x : ↥S, f (e.symm x) ≤ M * (ℓ x)⁻¹ ^ 3) :
    Motion.Prices S (M * K^3) f := by
  refine ⟨e, fun i => ?_⟩
  let x := e i
  let a := Packing.radius S x.val
  have ha : 0 < a := Packing.radius_pos S x.val
  have hdiv : a / K ≤ ℓ x := by
    exact (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hℓ x)
  calc
    f i ≤ M * Packing.weight (ℓ x) := by
      simpa only [x, e.symm_apply_apply, Packing.weight] using hf x
    _ ≤ M * Packing.weight (a / K) :=
      mul_le_mul_of_nonneg_left (Packing.weight_anti (div_pos ha hK) hdiv) hM
    _ = (M * K^3) * Packing.weight a := by
      rw [Packing.weight, Packing.weight, inv_div, div_eq_mul_inv, mul_pow, mul_assoc]
