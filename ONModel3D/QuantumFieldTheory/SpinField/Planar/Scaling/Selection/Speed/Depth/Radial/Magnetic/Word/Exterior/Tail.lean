module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply

/-! A fixed rapid potential can be truncated at the moving radius
inside a product with any polynomially bounded local table. The
error decays in every weighted moment seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk) (L : Module.Dual ℝ (regular hk)) (S : Finset Site)

open Insertion (crop)
open Moment (size price size_nonneg)

theorem crop_bound (x : regular hk) (n a k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    stageWeight a n * size hk k p (x - crop hk n x).val ≤ size hk (a+k) p x.val := by
  refine hasSum_le ?_ ((Moment.total hk k p hp (x - crop hk n x)).mul_left (stageWeight a n))
    (Moment.total hk (a+k) p hp x)
  intro j
  rw [Moment.price,Moment.price,Submodule.coe_sub,map_sub,show (crop hk n x).val =
    (source hk).localize (cubes.box (n+1)) x.val from rfl,Sample.slice_localize]
  split
  · rw [sub_self,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ..),toReal_eLpNorm,lpNorm_zero,mul_zero,mul_zero]
    exact Moment.price_nonneg ..
  rename_i hj
  rw [sub_zero,← mul_assoc,Magnetic.Word.Density.weight_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (add_le_add (Nat.cast_le.mpr (show n ≤ j by omega)) le_rfl) _)
        (Magnetic.Word.Density.weight_nonneg ..)) lpNorm_nonneg

open Critical Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}

theorem vanish (v : Model Q Δ m A) (x : regular v.fixed) {f : ℕ → regular v.fixed}
    (hf : Moderate f) (hs : ∀ n, Supported (box n) (f n)) (a k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n => stageWeight a n * size v.fixed k p
      (times (x - crop v.fixed n x) (f n)).val) atTop (𝓝 0) := by
  have h₂ : 2 ≤ 2*p := by omega
  obtain ⟨d,C,hC,h⟩ := hf (2*p) h₂
  let l := a + (k+2) + d + 1
  let U := 4 * 2^k * (4 * 2^(k+1) * C) * size v.fixed (l+(k+1)) (2*p) x.val
  have ht : Tendsto (fun n : ℕ => U / (n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg
    (Magnetic.Word.Density.weight_nonneg ..) (size_nonneg ..)) ?_ ht
  filter_upwards [h] with n hn
  have hy := (Insertion.Variation.local_size (m := k+1) h₂
    (show Supported (cubes.box (n+1)) (f n) from hs n)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn
        (Magnetic.Word.Density.weight_nonneg ..)) (by positivity))
  have hm := (Selection.Return.Local.Product.times_size v k hp
    (x - crop v.fixed n x) (f n)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hy (size_nonneg ..)) (by positivity))
  rw [le_div_iff₀ (by positivity : 0 < (n+1:ℝ))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (Magnetic.Word.Density.weight_nonneg ..)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (crop_bound x n l (k+1) h₂)
    (show 0 ≤ 4 * 2^k * (4 * 2^(k+1) * C) by positivity))
  unfold l stageWeight
  rw [pow_add _ (a+(k+2)+d),pow_add _ (a+(k+2)),pow_add _ a,pow_one]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
