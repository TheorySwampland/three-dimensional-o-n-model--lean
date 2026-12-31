module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Moment

/-! The signed reading and its table agree asymptotically on
products of one fixed regular test with a moving local test. The
latter may grow polynomially in each moment. -/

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

variable (hL : L ∈ space v.fixed) (hC : Letter.Packet.Controlled L)

def deficit (v : Letter.Packet.Field.Model Q Δ m A) (L : Module.Dual ℝ (regular v.fixed))
    (n : ℕ) : Module.Dual ℝ (regular v.fixed) where
  toFun x := L x - ⟪x.val,(table v.estimates L (box n)).val⟫
  map_add' x y := by rw [map_add,Submodule.coe_add,inner_add_left]; abel
  map_smul' t x := by rw [map_smul,Submodule.coe_smul_of_tower,real_inner_smul_left,
    RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_sub]

theorem local_zero {n : ℕ} {x : X} (hx : Supported (box n) x) : deficit v L n x = 0 :=
  sub_eq_zero.mpr (pairing v.estimates L _ _ hx).symm

include hL hC

theorem residual_limit {f : ℕ → X} (hf : Moderate f) (hs : ∀ n, Supported (box n) (f n))
    (x : X) : Tendsto (fun n => deficit v L n (times x (f n))) atTop (𝓝 0) := by
  obtain ⟨k,p,hp,C,hc,h⟩ := hC
  obtain ⟨B,hB,d,hb⟩ := growth v.estimates hL 2 le_rfl
  let y n := times (x - crop v.fixed n x) (f n)
  have he (n) : deficit v L n (times x (f n)) =
      L (y n) - ⟪(y n).val,(V (box n)).val⟫ := by
    have hh : y n = times x (f n) - times (crop v.fixed n x) (f n) := by
      dsimp only [y]
      rw [times_comm,show times (f n) _ = multiply (f n) _ from rfl,map_sub,
        times_comm x,times_comm (crop ..)]
      rfl
    change _ = deficit v L n (y n)
    rw [hh,map_sub,local_zero ((crop_supported v.fixed n x).times (hs n)),sub_zero]
  have h₁ : Tendsto (fun n => L (y n)) atTop (𝓝 0) := by
    have ht := (vanish v x hf hs 0 k hp).const_mul C
    simp only [stageWeight,pow_zero,one_mul,mul_zero] at ht
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => h _) ht)
  have h₂ : Tendsto (fun n => ⟪(y n).val,(V (box n)).val⟫) atTop (𝓝 0) := by
    have ht := (vanish v x hf hs d 0 (le_refl 2)).const_mul B
    rw [mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    have hn := (Moment.two_le le_rfl (regular_moment (V (box n)) 2)).trans (hb n _ le_rfl)
    rw [← mul_assoc,mul_comm]
    exact (norm_inner_le_norm ..).trans
      (mul_le_mul (Letter.Center.Test.norm_le _) hn (norm_nonneg _) (size_nonneg ..))
  simp_rw [he]
  simpa only [sub_zero] using h₁.sub h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
