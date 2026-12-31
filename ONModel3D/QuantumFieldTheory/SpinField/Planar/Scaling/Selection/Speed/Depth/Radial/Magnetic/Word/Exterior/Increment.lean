module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Fast

/-! A real screen on a single moving observation suffices for
all signed coefficients. Their polynomial seminorm cost is absorbed
before summing the increments of the exterior projection. -/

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

open Insertion.Variation (local_size)

def step (v : Model Q Δ m A) (D n : ℕ) (x : regular v.fixed) :=
  projection v D (n+1) x - projection v D n x

def Protect (v : Model Q Δ m A) : Prop :=
  ∀ u : ℕ → ℕ, (∀ n, u n ≤ n) → ∀ f : ℕ → regular v.fixed,
    Moderate f → (∀ n, Supported (box (2*n)) (f n)) →
    Small (fun n => step v (u n) n (f n))

variable {u : ℕ → ℕ} {f : ℕ → regular v.fixed}

theorem reindex (hu : ∀ n, u n ≤ n) (hf : Tame v f) :
    Moderate (fun n => f (u n)) := by
  intro p hp
  obtain ⟨C,hC,b,hb⟩ := hf 0 p hp
  refine ⟨b,C,hC,.of_forall fun n => ?_⟩
  exact (Letter.Center.Test.lp_le hp (f (u n))).trans ((hb _).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr (hu n)) le_rfl) b) hC))

theorem step_supported (v : Model Q Δ m A) (D n : ℕ) (x : regular v.fixed) :
    Supported (cubes.box (4*(n+1)+1)) (step v D n x) := by
  have h (j) : Supported (curtain D j) (projection v D j x) := project_local _ _
  refine ((h (n+1)).mono sdiff_subset).sub ((h n).mono (sdiff_subset.trans ?_))
  exact cubes.increase (show 4*n+1 ≤ 4*(n+1)+1 by omega)

theorem priced_small (hu : ∀ n, u n ≤ n) (hf : Small f)
    (hs : ∀ n, Supported (cubes.box (4*(n+1)+1)) (f n)) :
    Fast (fun n => term d (law s (u n)) (f n)) := by
  obtain ⟨k,p,hp,C,hC,b,hb⟩ := family s d
  have hy (n : ℕ) : stageWeight (k+1) (4*(n+1)) ≤ 5^(k+1) * stageWeight (k+1) n := by
    unfold stageWeight
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  refine Fast.of_bound fun a => ⟨C * (4*2^k * 5^(k+1)),?_⟩
  filter_upwards [(hf p hp (a+b+(k+1))).tendsto_atTop_zero.eventually_le_const zero_lt_one] with n hn
  have h₀ : stageWeight b (u n) ≤ stageWeight b n :=
    pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr (hu n)) le_rfl) _
  have h₁ := (local_size (m := k) hp (hs n)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hy n) (moment_nonneg ..)) (by positivity))
  rw [← Real.norm_eq_abs]
  have h₂ := (hb (u n) (f n)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₀ hC) h₁
      (size_nonneg ..) (mul_nonneg hC (weight_nonneg ..)))
  refine (mul_le_mul_of_nonneg_left h₂ (weight_nonneg ..)).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_right
    (show 0 ≤ C * (4*2^k * 5^(k+1)) by positivity) hn)
  rw [weight_mul (a+b),weight_mul a]
  exact le_of_eq (by ring)

theorem approximate (h : Protect v) (hf : Tame v f)
    (hs : ∀ n, Supported (box (2*n)) (f n)) :
    Fast (fun D => term d (law s D) (f D) - term d (law s D) (projection v D D (f D))) := by
  refine Fast.telescope (F := fun D n => term d (law s D) (projection v D n (f D)))
    (fun D => recovery s D d (f D)) ?_
  intro u hu
  have hh (n) : Supported (box (2*n)) (f (u n)) :=
    (hs (u n)).mono (cubes.increase (show 2*u n+1 ≤ 2*n+1 by have := hu n; omega))
  simp only [← map_sub]
  exact priced_small s d hu (h u hu _ (reindex hu hf) hh) (fun _ => step_supported ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
