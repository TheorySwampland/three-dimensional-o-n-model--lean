module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancel the physical Jacobian against the sphere volume before estimating the joint discrepancy as a linear form on the unit diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Network
open Network.Flow (Frame Sphere Fit Tuning Hulled Legal)
open Flow.Mark (Book Space Leg token)
open WordJet (Direction testNorm)
open QFTInfra.Foundation (Point radius)
open Reconcile.Dynamic (dual state)
open scoped Classical Matrix Topology

variable {κ : Type}
open Flow.Mark (affine)
open PowerSeries (coeff C)
open Relay.Era (recent)
variable [Fintype κ] [DecidableEq κ] (b : Book κ) (F : Frame κ)
    (L : Space Direction →ₗ[Direction] Direction) (g q : Sphere)
    (T : ℕ → κ → ℕ → ℝ) (m : ℕ) (X : Space Direction)

variable (Y : Space Direction →ₗ[Direction] Direction)
    {k n : ℕ} {H D Z : ℝ}

def difference : Space Direction →ₗ[Direction] Direction :=
  C ((Gram.position g q).2.val^3) • (Y.comp (affine Direction g).toLinearMap) -
    column b F L q T m

theorem coeff_difference :
    coeff n (difference b F L g q T m Y X) =
      (Gram.position g q).2.val^3 * coeff n (Y (affine Direction g X)) -
        coeff n (column b F L q T m X) := by
  rw [difference,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,smul_eq_mul,PowerSeries.coeff_C_mul]
  rfl

theorem zero (hY : Y 1 = 0) (hL : L 1 = 1) : difference b F L g q T m Y 1 = 0 := by
  rw [difference,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,map_one,hY,smul_zero,vacuum _ _ _ _ _ _ hL,sub_zero]

theorem tick (L' : Space Direction →ₗ[Direction] Direction)
    (hY : |coeff n (Y (affine Direction g X)) -
      ((Gram.position g q).2.val^3)⁻¹ * recent
        (fun l i j => coeff j (L' (affine Direction g X *
          Limb.current b F L' (Gram.position g q) l i))) T m n| ≤ Z)
    (hL : |coeff n (column b F (Gram.localize L' g) q T m X) -
      coeff n (column b F L q T m X)| ≤ D) :
    |coeff n (difference b F L g q T m Y X)| ≤ (Gram.position g q).2.val^3 * Z + D := by
  have hv := pow_pos (Gram.position g q).2.property 3
  rw [coeff_difference]
  refine (abs_sub_le _ (coeff n (column b F (Gram.localize L' g) q T m X)) _).trans
    (add_le_add ?_ hL)
  rw [affine_column,coefficient]
  have ht := mul_le_mul_of_nonneg_left hY hv.le
  rw [show ∀ r : ℝ, (Gram.position g q).2.val^3 * |r| = |(Gram.position g q).2.val^3*r| from
    fun _ => by rw [abs_mul,abs_of_pos hv]] at ht
  rw [mul_sub,mul_inv_cancel_left₀ hv.ne'] at ht
  exact ht

theorem piece_bound {f : Direction} (h : ∀ i ≤ k, |coeff i f| ≤ H) :
    testNorm k 1 f ≤ (k+1:ℝ)*H := by
  rw [Screen.norm_sum]
  refine (sum_le_sum (s := range (k+1)) (g := fun _ => H) fun i hi =>
    h i (mem_range_succ_iff.mp hi)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem normalized (hn : n ≤ k)
    (h : testNorm k 1 (difference b F L g q T m Y X) ≤ H) :
    |g.2.val^3 * coeff n (Y (affine Direction g X)) -
      (q.2.val^3)⁻¹ * coeff n (column b F L q T m X)| ≤ (q.2.val^3)⁻¹ * H := by
  have he : |coeff n (difference b F L g q T m Y X)| ≤ H := by
    rw [Screen.norm_sum] at h
    exact (single_le_sum (f := fun i => |coeff i (difference b F L g q T m Y X)|)
      (fun _ _ => abs_nonneg _) (mem_range_succ_iff.mpr hn)).trans h
  rw [coeff_difference] at he
  have hv := pow_pos q.2.property 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (inv_pos.mpr hv).le)
  rw [show ∀ r : ℝ, (q.2.val^3)⁻¹ * |r| = |(q.2.val^3)⁻¹*r| from
    fun _ => by rw [abs_mul,abs_of_pos (inv_pos.mpr hv)],mul_sub]
  change |g.2.val^3 * _ - _| ≤ |(q.2.val^3)⁻¹ * ((g.2.val*q.2.val)^3 * _) - _|
  rw [mul_pow,mul_assoc,mul_left_comm (q.2.val^3)⁻¹,inv_mul_cancel_left₀ hv.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
