module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Polynomial

/-! Uniform spatial seminorms for the entire region. Each
translation costs one spatial power. For the correction, every
translated slice is bounded by a summable sequence independent of
the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open Meet.Restart.Layer (region shiftMap rim extension extension_bound extension_local
  extension_norm correction)
open Selection.Return.Local
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field (Model)
open Letter.Period.Local.Control (size_smul)
open Moment (size size_nonneg)
open Insertion.Variation (size_add local_size)
open Magnetic.Word.Density (weight_nonneg weight_mul)
open MeasureTheory Filter Finset
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
local notation "X" => regular v.fixed

variable (v) (x : regular v.fixed) (k : ℕ) {p : ℕ}

theorem region_size (hp : 2 ≤ p) :
    Density.Polynomial id (fun D => size v.fixed k p (region v.fixed v.homogeneous x D).val) := by
  let W := size v.fixed (k+1) p x.val
  have hw : 0 ≤ W := size_nonneg ..
  refine ⟨8*(4*2^k*2^(k+1)*W),by positivity,3+(k+1),fun D => ?_⟩
  have hc : ((box D).card:ℝ) ≤ 8 * stageWeight 3 D := by
    refine Meet.Restart.Layer.card_bound 0 D ?_
    intro u hu
    simpa only [zero_add] using (StatisticalMechanics.mem_move (Λ := box D) 0 u).mpr hu
  have ht (u) (hu : u ∈ box D) : size v.fixed k p (shiftMap v.fixed v.homogeneous u x).val ≤
      4*2^k * (2^(k+1) * stageWeight (k+1) D) * W := by
    refine (Product.shift_size v k hp u x).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hw
    rw [stageWeight,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [mem_box_norm.mp hu,norm_nonneg u]) _
  refine (Band.Path.size_sum (v := v) (box D) (fun u => shiftMap v.fixed v.homogeneous u x)
    k hp).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul,weight_mul 3 (k+1)]
  have hw₁ := weight_nonneg (k+1) D
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*2^k * (2^(k+1) * stageWeight (k+1) D) * W)).trans_eq ?_
  simp only [id]
  ring

theorem correction_size (hp : 2 ≤ p) (D : ℕ) :
    size v.fixed k p (correction v.fixed v.homogeneous x D).val ≤
      (4 * 2^k * 3^(k+1) * 64) * size v.fixed (k+1+3) p x.val := by
  let F := extension v.fixed x D
  have ht := (Moment.total v.fixed (k+1+3) p hp x).mul_left (4 * 2^k * 3^(k+1) * 64)
  have he (r) : size v.fixed k p (F r).val ≤
      (4 * 2^k * 3^(k+1) * 64) * Moment.price v.fixed (k+1+3) p x.val r := by
    have hr : stageWeight (k+1) (2*r+r) ≤ 3^(k+1) * stageWeight (k+1) r := by
      unfold stageWeight
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have hs : Insertion.Supported (cubes.box (2*r+r+1)) (F r) := extension_local v.fixed x D r
    refine (local_size (m := k) hp hs).trans (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hr (extension_bound v.fixed v.homogeneous x D r p hp)
        (Insertion.moment_nonneg ..) (mul_nonneg (by positivity) (weight_nonneg ..)))
          (by positivity)) ?_)
    simp only [Moment.price,stageWeight,pow_add]
    exact le_of_eq (by ring)
  have hs := (extension_norm v.fixed v.homogeneous x D).of_norm
  have hm : Summable (fun r => size v.fixed k p (F r).val) :=
    .of_nonneg_of_le (fun _ => size_nonneg ..) he ht.summable
  exact (Letter.Center.Test.sum_le (f := F) hp hs hm).trans (hasSum_le he hm.hasSum ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
