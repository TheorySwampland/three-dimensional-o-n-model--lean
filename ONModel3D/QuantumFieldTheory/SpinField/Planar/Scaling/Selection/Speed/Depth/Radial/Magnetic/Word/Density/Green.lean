module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Posterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Finite

/-! Only the first n terms of the Green orbit pay in the first moment.
The remaining geometric sum can be paid at every polynomial order in
the original spatial norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
open Letter.Center.Test (green orbit norm_le summable_norm summable_size)
open Meet.Restart.Layer (unitTest average law_integral)
open Moment (size size_nonneg)

theorem law_le (x : regular hk) : ‖average hk x‖ ≤ moment 1 x := by
  change ‖(source hk).law x.val‖ ≤ _
  rw [law_integral,one]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := q.toMeasure) (fun a => x.val a)

variable (e : Estimates hk)

theorem orbit_le (t : ℕ) (x : regular hk) :
    moment 1 (orbit e x t) ≤ (1 + moment 1 (unitTest e)) * moment 1 x := by
  have hm : (step hk ^ t) x.val ∈ regular hk := by
    induction t with
    | zero => exact x.property
    | succ j ih =>
      rw [pow_succ']
      exact LocalTest.regular_step e ⟨_,ih⟩
  let z : regular hk := ⟨_,hm⟩
  have hz : moment 1 z ≤ moment 1 x := by
    simp only [moment,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (regular_moment x 1).eLpNorm_ne_top
      (Moment.step_pow hk t x.val le_rfl)
  refine (Letter.Period.Local.Control.moment_sub le_rfl z
    (average hk x • unitTest e)).trans ?_
  rw [Insertion.moment_smul,add_mul,one_mul,mul_comm _ (moment 1 x)]
  exact add_le_add hz (mul_le_mul_of_nonneg_right (law_le x) (moment_nonneg ..))

set_option maxHeartbeats 1000000 in
theorem tail (k : ℕ) :
    ∃ g : regular hk → ℝ, RegularBound g ∧ ∀ n x,
      stageWeight k n * moment 1 (green e x - ∑ t ∈ range n, orbit e x t) ≤ g x := by
  obtain ⟨r,C,hr,hu,hC,h⟩ := Moment.decay e 0 2 le_rfl
  let a := fun t => stageWeight k t * r^t * C
  have ha : Summable a := (weight_sum k hr hu).mul_right C
  have h₀ (t) : 0 ≤ a t := mul_nonneg (mul_nonneg (weight_nonneg ..) (pow_nonneg hr.le _)) hC
  refine ⟨fun x => (∑' t, a t) * size hk (input 0) 4 x.val,
    ⟨input 0,4,by decide,_,tsum_nonneg h₀,fun _ => le_rfl⟩,fun n x => ?_⟩
  have he : (green e x - ∑ t ∈ range n, orbit e x t).val =
      ∑' j, (orbit e x (j+n)).val := by
    rw [Submodule.coe_sub,Submodule.coe_sum]
    change (∑' t, (orbit e x t).val) - _ = _
    rw [← (Letter.Center.Test.summable e x).sum_add_tsum_nat_add n,add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (one_le _) (weight_nonneg k n)).trans ?_
  rw [he]
  have hs := (summable_nat_add_iff n).mpr (summable_norm (summable_size e x 0 2 le_rfl))
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (weight_nonneg ..)).trans ?_
  dsimp only
  rw [← tsum_mul_left,← tsum_mul_right]
  have hs' := ha.mul_right (size hk (input 0) 4 x.val)
  have hi : Function.Injective (fun j : ℕ => j+n) := fun _ _ hj => Nat.add_right_cancel hj
  refine (hs.mul_left _).tsum_le_tsum (fun j => ?_) (hs'.comp_injective hi) |>.trans
    (tsum_comp_le_tsum_of_inj hs' (fun t => mul_nonneg (h₀ t) (size_nonneg ..)) hi)
  have hw : stageWeight k n ≤ stageWeight k (j+n) := pow_le_pow_left₀
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left n j)) (1:ℝ)) _
  refine (mul_le_mul hw ((norm_le (orbit e x (j+n))).trans (h (j+n) x)) (norm_nonneg _)
    (weight_nonneg ..)).trans_eq ?_
  simp only [a,mul_assoc]
  rfl

theorem green_admissible : Admissible (green e) := by
  refine ⟨⟨1,fun k => ?_⟩,fun i p hp =>
    Letter.Period.Local.Control.green e ⟨i,p,hp,1,zero_le_one,fun _ => by rw [one_mul]⟩⟩
  let C := 1 + moment 1 (unitTest e)
  have hc : 0 ≤ C := add_nonneg zero_le_one (moment_nonneg ..)
  obtain ⟨g,hg,ht⟩ := tail e k
  refine ⟨C,hc,g,hg,fun n x => ?_⟩
  let y := ∑ t ∈ range n, orbit e x t
  have hy : moment 1 y ≤ (n+1:ℝ) * (C * moment 1 x) := by
    refine (Letter.Period.Local.Control.moment_sum le_rfl (range n) (orbit e x)).trans ?_
    refine (sum_le_sum fun t _ => orbit_le e t x).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hc (moment_nonneg ..))
  have he : moment 1 (green e x) ≤ moment 1 y + moment 1 (green e x - y) := by
    simpa only [add_sub_cancel] using moment_add le_rfl y (green e x - y)
  refine (mul_le_mul_of_nonneg_left he (weight_nonneg ..)).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hy (weight_nonneg ..)).trans_eq ?_) (ht n x)
  unfold stageWeight
  rw [pow_succ]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
