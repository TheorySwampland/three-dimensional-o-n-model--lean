module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Clip

/-! An ordinary exponential estimate on bounded local cylinders
suffices for a rapidly summable error in all finite moments for
polynomially bounded moving inputs. -/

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
variable {r : ℕ} (s : Setup v r) (D : ℕ) (d : Fin r →₀ ℕ)

def Barrier (v : Model Q Δ m A) :=
  ∃ C ≥ (0:ℝ), ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ᶠ n in atTop, ∀ D ≤ n, ∀ T > (0:ℝ),
      ∀ f : (↥(box (2*n)) → A) → ℝ, (∀ x, |f x| ≤ T) →
        moment 1 (step v D n (cylinder v.fixed f)) ≤ T * (C * stageWeight 2 n * r^n)

theorem protection (h : Barrier v) : Protect v := by
  obtain ⟨C,hC,r,hr,hr',h⟩ := h
  intro u hu f hf hs
  have hm : Moderate (fun n => step v (u n) n (f n)) := by
    intro p hp
    obtain ⟨d,B,hB,hb⟩ := hf p hp
    refine ⟨d,2*B,mul_nonneg zero_le_two hB,?_⟩
    filter_upwards [hb] with n hn
    rw [mul_assoc]
    exact (step_moment v (by omega : 1 ≤ p) ..).trans (mul_le_mul_of_nonneg_left hn zero_le_two)
  refine Insertion.small_of_one hm fun k => ?_
  obtain ⟨d,B,hB,hb⟩ := hf 2 le_rfl
  let a := k+d*2+2
  have hh := (Density.finite.mul_left (2*B^2)).add ((weight_sum (k+a+2) hr hr').mul_left C)
  refine hh.of_norm_bounded_eventually_nat ?_
  filter_upwards [hb,h] with n hn he
  have ht : 0 < stageWeight a n := zero_lt_one.trans_le (weight_one ..)
  have hu' := clipped v (u n) n ht (he (u n) (hu n) _ ht) (f n) (hs n)
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg ..) (moment_nonneg ..))]
  refine (mul_le_mul_of_nonneg_left hu' (weight_nonneg ..)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (moment_nonneg ..) hn 2) ht.le)
      zero_le_two) (weight_nonneg ..)).trans_eq ?_
    dsimp only [a,stageWeight]
    rw [pow_add _ (k+d*2),pow_add _ k,pow_mul]
    field_simp
  rw [weight_mul (k+a),weight_mul k]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
