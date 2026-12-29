module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Moment

/-! Group the discarded normal layers by the radius of a letter
increment. Their total triangular weight at depth n is at most n,
also after reflection in the separating plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter MeasureTheory
open LocalTest (regular regular_moment)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

variable (x : regular v.fixed) (L : ℕ)

open Meet.Restart.Layer (translate translate_norm shiftMap_apply slice_hasSum finite_lp)
open Meet.Restart.Layer.Cubic (smul_lp)
open Finset

def layer (n : ℕ) (y : Tangent) : regular v.fixed :=
  ∑ j ∈ positive L with j ≤ (n:ℤ), weight L j • atSite v (piece x n) j y

def reflectedLayer (n : ℕ) (y : Tangent) : regular v.fixed :=
  ∑ j ∈ positive L with j ≤ (n:ℤ), weight L j • atSite v (piece x n) (1-j) y

private theorem translated_tail (j : ℤ) (y : Tangent) :
    HasSum (fun n : ℕ => if j ≤ (n:ℤ) then (atSite v (piece x n) j y).val else 0)
      ((atSite v x j y).val - ∑ n ∈ range j.toNat, (atSite v (piece x n) j y).val) := by
  let f := fun n => (atSite v (piece x n) j y).val
  have ht : HasSum f (atSite v x j y).val :=
    (translate v.homogeneous (site j y)).hasSum (slice_hasSum v.fixed x)
  let g := fun n => if n < j.toNat then f n else 0
  have hg : HasSum g (∑ n ∈ range j.toNat, f n) := by
    have hh : HasSum g (∑ n ∈ range j.toNat, g n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right (mt mem_range.mpr hn)
    rwa [show (∑ n ∈ range j.toNat, g n) = ∑ n ∈ range j.toNat, f n from
      sum_congr rfl fun _ hn => ite_eq_left (mem_range.mp hn)] at hh
  refine (ht.sub hg).congr_fun fun n => ?_
  unfold g f
  split_ifs <;> first | omega | exact (sub_self _).symm | exact (sub_zero _).symm

theorem layer_sum (y : Tangent) :
    HasSum (fun n => (layer v x L n y).val) (loss v x L y).val := by
  have ht := hasSum_sum (s := positive L) fun j _ =>
    (translated_tail v x j y).const_smul (weight L j)
  simp only [loss,forward,retained,layer,sum_filter,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Submodule.coe_sub,smul_sub,sum_sub_distrib,smul_ite,smul_zero,
    apply_ite Subtype.val,Submodule.coe_zero] at ht ⊢
  exact ht

variable {x}

theorem reflected_sum (hx : x ∈ v.U.Sym v.fixed) (L : ℕ) (y : Tangent) :
    HasSum (fun n => (reflectedLayer v x L n y).val) (opposite v x L y).val := by
  have he (n) : theta v (layer v x L n y) = reflectedLayer v x L n y := by
    rw [layer,reflectedLayer,map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul,atSite,theta_piece v hx]; rfl
  have ht := ((translate v.homogeneous (site 1 0)).comp (v.U.operator reflect)).hasSum
    (layer_sum v x L y)
  exact ht.congr_fun fun n => congrArg Subtype.val (he n).symm

variable (x)

private theorem layer_bound (n : ℕ) (y : Tangent) (p : ℕ) (hp : 1 ≤ p) (d : ℤ → ℤ) :
    lpNorm (∑ j ∈ positive L with j ≤ (n:ℤ),
      weight L j • atSite v (piece x n) (d j) y : regular v.fixed).val p v.q.toMeasure ≤
      (n:ℝ) * lpNorm (piece x n).val p v.q.toMeasure := by
  rw [Submodule.coe_sum]
  refine (finite_lp _ (fun j => (weight L j • atSite v (piece x n) (d j) y :
    regular v.fixed).val) hp (fun _ _ => regular_moment _ p)).trans ?_
  simp only [Submodule.coe_smul_of_tower,smul_lp,Real.norm_of_nonneg (weight_nonneg _ _),
    atSite,shiftMap_apply,translate_norm,← sum_mul]
  exact mul_le_mul_of_nonneg_right (weight_sum_le L n) lpNorm_nonneg

theorem layer_norm (n : ℕ) (y : Tangent) (p : ℕ) (hp : 1 ≤ p) :
    lpNorm (layer v x L n y).val p v.q.toMeasure ≤
      (n:ℝ) * lpNorm (piece x n).val p v.q.toMeasure :=
  layer_bound v x L n y p hp id

theorem reflected_norm (n : ℕ) (y : Tangent) (p : ℕ) (hp : 1 ≤ p) :
    lpNorm (reflectedLayer v x L n y).val p v.q.toMeasure ≤
      (n:ℝ) * lpNorm (piece x n).val p v.q.toMeasure :=
  layer_bound v x L n y p hp (fun j => 1-j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
