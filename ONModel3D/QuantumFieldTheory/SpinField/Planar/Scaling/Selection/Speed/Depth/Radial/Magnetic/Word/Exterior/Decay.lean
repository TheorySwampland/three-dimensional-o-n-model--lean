module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Local

/-! A rapid moment error with polynomial growth in every spatial
seminorm is rapid in every such seminorm. Split the test at a
polynomial radius chosen after fixing the desired accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)
variable {f g : ℕ → regular v.fixed}

theorem crop_moment (x : regular v.fixed) (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    moment p (crop v.fixed n x) ≤ moment p x := by
  rw [moment,moment,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (regular_moment x p).eLpNorm_ne_top
    (localize_moment v.fixed _ x.val p (by omega))

theorem decay (hf : Tame v f) (hm : Small f) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Fast (fun n => size v.fixed k p (f n).val) := by
  obtain ⟨C,hC,d,h⟩ := hf (1+k) p hp
  refine Fast.of_bound fun a => ⟨C + 4*2^k * 2^(k+1),?_⟩
  let b := a+d
  filter_upwards [(hm p hp (a+b*(k+1))).tendsto_atTop_zero.eventually_le_const zero_lt_one]
    with n hn
  let R := (n+1)^b
  have hR : (R:ℝ) = stageWeight b n := by simp [R,stageWeight]
  let z := crop v.fixed R (f n)
  have h₁ : stageWeight a n * size v.fixed k p (f n-z).val ≤ C := by
    have hh : stageWeight b n ≤ stageWeight 1 R := by
      rw [show stageWeight 1 R = (R+1:ℝ) by simp [stageWeight],hR]
      exact le_add_of_nonneg_right zero_le_one
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (weight_one d n))
    rw [mul_right_comm,← weight_mul]
    exact (mul_le_mul_of_nonneg_right hh (size_nonneg ..)).trans
      ((crop_bound (f n) R 1 k hp).trans (h n))
  have h₂ : stageWeight a n * size v.fixed k p z.val ≤ 4*2^k * 2^(k+1) := by
    have hr : stageWeight (k+1) R ≤ 2^(k+1) * stageWeight (b*(k+1)) n := by
      rw [show stageWeight (b*(k+1)) n = (stageWeight b n)^(k+1) from pow_mul _ _ _,
        ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [hR,two_mul]
      exact add_le_add le_rfl (weight_one ..)
    have hs : Supported (cubes.box (R+1)) z := crop_supported v.fixed R (f n)
    have hv := (local_size (m := k) hp hs).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hr (crop_moment (v := v) (f n) R hp) (moment_nonneg ..)
        (mul_nonneg (by positivity) (weight_nonneg ..))) (by positivity))
    refine (mul_le_mul_of_nonneg_left hv (weight_nonneg ..)).trans ?_
    refine le_trans ?_ (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 4*2^k * 2^(k+1)) hn)
    rw [weight_mul a]
    exact le_of_eq (by ring)
  have he := Insertion.Variation.size_add k hp (f n-z) z
  rw [sub_add_cancel] at he
  rw [abs_of_nonneg (size_nonneg ..)]
  exact (mul_le_mul_of_nonneg_left he (weight_nonneg ..)).trans
    ((mul_add ..).le.trans (add_le_add h₁ h₂))

theorem family_fast {L : ℕ → regular v.fixed → ℝ} (h : Family v (fun D x => ‖L D x‖))
    (hf : Tame v f) (hm : Small f) : Fast (fun D => L D (f D)) := by
  obtain ⟨k,p,hp,C,hC,b,hb⟩ := h
  refine Fast.of_bound fun a => ⟨C,?_⟩
  filter_upwards [decay hf hm k hp (a+b)] with D hD
  rw [abs_of_nonneg (size_nonneg ..),weight_mul] at hD
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hb D _) (weight_nonneg ..)).trans
    (le_trans ?_ (mul_le_of_le_one_right hC hD))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
