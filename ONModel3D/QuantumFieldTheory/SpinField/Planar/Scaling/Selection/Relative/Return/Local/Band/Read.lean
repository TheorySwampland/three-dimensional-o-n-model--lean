module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Enlarge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial eigenvector gives a physical coefficient on each finite
letter box. The regular layer expansion extends the coefficient with
the polynomial weight appropriate to its energy. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical MeasureTheory Reference Meet.Reading Meet.Reading.Orbit Stress
open Letter.Packet Letter.Packet.Field
open Stress.Insertion.Radial (Eigen UnitRadius flow flow_symm)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open LocalTest (regular)
open Orbit.Moment (price size total)
open Finset
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {w : space Q Δ}

private theorem box_increase {j n : ℕ} (h : j ≤ n) : box j ⊆ box n :=
  cubes.increase (Nat.succ_le_succ h)

private theorem ball_increase {j n : ℕ} (h : j ≤ n) :
    (Model.ball j).val ≤ (Model.ball n).val := by
  change 2*((j:ℝ)+1) ≤ 2*((n:ℝ)+1)
  exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr h) le_rfl) (by positivity)

private def cylinderVector (n : ℕ) :
    ((↥(box n) → A) → ℝ) →ₗ[ℝ] Radial.interior Q 0 (Model.ball n) where
  toFun f := (v.cylinder f).vector v.system
  map_add' f g := Subtype.ext (map_add (Plane.Lift.table v n) f g)
  map_smul' c f := Subtype.ext (map_smul (Plane.Lift.table v n) c f)

private def cylinderRead (n : ℕ) : ((↥(box n) → A) → ℝ) →ₗ[ℝ] space Q Δ :=
  (Radial.inward v.system 0 (Model.ball n)).toLinearMap.comp (cylinderVector v n)

private def averageSlice (n : ℕ) :
    regular v.fixed →ₗ[ℝ] ((↥(box n) → A) → ℝ) :=
  LinearMap.pi fun y => ((source v.fixed).average (box n) y).toLinearMap.comp
    (((source v.fixed).slice cubes n).toLinearMap.comp (regular v.fixed).subtype)

private theorem expand_averageSlice (x : regular v.fixed) (n : ℕ) :
    (piece x n).val = (Hilbert.tests v.q).expand (box n) (averageSlice v n x) := by
  have hsmall : (source v.fixed).localize (cubes.box n) (piece x n).val = (piece x n).val :=
    piece_local x n
  have hbox : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  have h := (congrArg ((source v.fixed).localize (box n)) hsmall).symm.trans
    (((source v.fixed).localize_large hbox (piece x n).val).trans hsmall)
  rw [Sample.localize_apply,Sample.projection] at h
  exact h.symm

private def layer (d : ℝ) (w : space Q Δ) (n : ℕ) : regular v.fixed →ₗ[ℝ] ℝ where
  toFun x := (Model.ball n).val^d * ⟪cylinderRead v n (averageSlice v n x),w⟫
  map_add' x y := by simp only [map_add,inner_add_left,mul_add]
  map_smul' c x := by
    simp only [map_smul,real_inner_smul_left,RingHom.id_apply,smul_eq_mul]
    ring

private theorem layer_bound (d : ℝ) (w : space Q Δ) (x : regular v.fixed) (n : ℕ) :
    ‖layer v d w n x‖ ≤ ((2:ℝ)^d * ‖w‖) * price v.fixed ⌈d⌉₊ 2 x.val n := by
  have hc := Low.cylinder_bound (v := v) (averageSlice v n x)
  rw [← expand_averageSlice v x n] at hc
  have h₀ : 0 ≤ (2:ℝ)^d := Real.rpow_nonneg (by norm_num) _
  have hr : (Model.ball n).val^d ≤ (2:ℝ)^d * Orbit.weight ⌈d⌉₊ n := by
    change (2*((n:ℝ)+1))^d ≤ (2:ℝ)^d * ((n:ℝ)+1)^⌈d⌉₊
    rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)) (by positivity),← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
        (Nat.le_ceil d)) h₀
  change |(Model.ball n).val^d * ⟪(v.cylinder (averageSlice v n x)).read v.system,w⟫| ≤ _
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (Model.ball n).property _)]
  refine (mul_le_mul hr ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (abs_nonneg _)
    (mul_nonneg h₀ (zero_le_one.trans (Orbit.weight_one ..)))).trans_eq ?_
  simp only [price,← toReal_eLpNorm, ← Lp.norm_def, Nat.cast_ofNat]
  change _ = (2:ℝ)^d * ‖w‖ * (Orbit.weight ⌈d⌉₊ n * ‖(piece x n).val‖)
  ring

private theorem layer_summable (d : ℝ) (w : space Q Δ) (x : regular v.fixed) :
    Summable (fun n => ‖layer v d w n x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (layer_bound v d w x)
    ((total v.fixed ⌈d⌉₊ 2 le_rfl x).mul_left ((2:ℝ)^d * ‖w‖)).summable

/-- The physical reading at one exact radial energy on the regular
letter space. -/
def read (_hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w) :
    regular v.fixed →ₗ[ℝ] ℝ where
  toFun x := ∑' n, layer v d w n x
  map_add' x y := by
    simp only [map_add]
    exact (layer_summable v d w x).of_norm.tsum_add (layer_summable v d w y).of_norm
  map_smul' c x := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,tsum_mul_left]

theorem read_controlled (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w) :
    Controlled (read v hw) := by
  refine ⟨⌈d⌉₊,2,le_rfl,(2:ℝ)^d * ‖w‖,by positivity,fun x => ?_⟩
  let h := (total v.fixed ⌈d⌉₊ 2 le_rfl x).mul_left ((2:ℝ)^d * ‖w‖)
  exact (norm_tsum_le_tsum_norm (layer_summable v d w x)).trans
    (((layer_summable v d w x).tsum_le_tsum (layer_bound v d w x) h.summable).trans_eq h.tsum_eq)

include v in
private theorem scale_pair (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w)
    {r R : Spacing} (hr : r.val ≤ R.val) (z : space Q Δ) :
    R.val^d * ⟪flow (magneticExtension (normalizedKernel Q)) Δ (r.val/R.val) z,w⟫ =
      r.val^d * ⟪z,w⟫ := by
  have ht : UnitRadius (r.val/R.val) :=
    ⟨div_pos r.property R.property,(div_le_one R.property).mpr hr⟩
  rw [flow_symm v.system.geometry.conformal v.system.geometry.bounded ht,
    hw _ ht,real_inner_smul_right,← mul_assoc,← Real.mul_rpow R.property.le ht.1.le,
    mul_div_cancel₀ _ R.property.ne']

private theorem finite_read (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w)
    {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed}
    (hx : Localized n x) (hf : x.val = (Hilbert.tests v.q).expand (box n) f) :
    read v hw x = (Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫ := by
  have ha : ∑ j ∈ range (n+1), (piece x j).val = (Hilbert.tests v.q).expand (box n) f :=
    ((source v.fixed).sum_slice cubes n x.val).trans (hx.trans hf)
  change (∑' j, layer v d w j x) = _
  rw [tsum_eq_sum (s := range (n+1)) (fun j hj => ?_),
    Low.enlarge v x f ha (fun j => averageSlice v j x) (expand_averageSlice v x),
    sum_inner,mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    exact (scale_pair v hw (ball_increase (mem_range_succ_iff.mp hj)) _).symm
  · have h := Meet.Restart.Layer.supported_layer v.fixed hx
      (show n < j from not_le.mp (mt mem_range_succ_iff.mpr hj))
    have hz : averageSlice v j x = 0 := by
      funext y
      change (source v.fixed).average (box j) y ((source v.fixed).slice cubes j x.val) = 0
      rw [h,map_zero]
    change (Model.ball j).val^d * ⟪(v.cylinder (averageSlice v j x)).read v.system,w⟫ = 0
    rw [hz,Annulus.Local.read,show (v.cylinder (0 : (↥(box j) → A) → ℝ)).vector v.system =
      cylinderVector v j 0 from rfl,map_zero,map_zero,inner_zero_left,mul_zero]

theorem read_cylinder (hw : Eigen (magneticExtension (normalizedKernel Q)) Δ d w)
    {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) :
    read v hw x = (Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫ := by
  let h := box_increase (Nat.le_succ n)
  let g := f ∘ project h
  have hl : Localized (n+1) x := by
    change (source v.fixed).localize (box n) x.val = x.val
    rw [hx]
    exact (source v.fixed).localize_expand (Subset.refl _) _
  have hg : x.val = (Hilbert.tests v.q).expand (box (n+1)) g :=
    hx.trans ((Hilbert.tests v.q).expand_refine h f)
  have hm : mean v.W n f = mean v.W (n+1) g := mean_refine v.W h (fun _ => rfl)
  have hb := ball_increase (Nat.le_succ n)
  rw [finite_read v hw hl hg,Low.compare v (v.cylinder f) (v.cylinder g) hm hb]
  exact scale_pair v hw hb _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
