module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Truncate

/-! Clip a cylinder before taking the increment of its exterior
conditional. The two errors cost at most twice the second moment
divided by the clipping level. -/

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

open WordJet.Shield (cut cut_error cut_size)
open Insertion (moment_add moment_smul)

theorem project_moment (v : Model Q Δ m A) {p : ℕ} (hp : 1 ≤ p) (D n : ℕ)
    (x : regular v.fixed) : moment p (projection v D n x) ≤ moment p x := by
  rw [moment,moment,projection,restrict_eq,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (regular_moment x p).eLpNorm_ne_top
    (localize_moment v.fixed _ x.val p hp)

theorem step_moment (v : Model Q Δ m A) {p : ℕ} (hp : 1 ≤ p) (D n : ℕ)
    (x : regular v.fixed) : moment p (step v D n x) ≤ 2 * moment p x := by
  rw [step,sub_eq_add_neg,← neg_one_smul ℝ _,two_mul]
  refine (moment_add hp ..).trans (add_le_add (project_moment v hp D (n+1) x) ?_)
  rw [moment_smul,norm_neg,norm_one,one_mul]
  exact project_moment v hp D n x

theorem step_sub (v : Model Q Δ m A) (D n : ℕ) (x y : regular v.fixed) :
    step v D n (x-y) = step v D n x - step v D n y := by
  apply Subtype.ext
  simp only [step,projection,Submodule.coe_sub,restrict_eq,map_sub]
  abel

theorem clipped (v : Model Q Δ m A) (D n : ℕ) {T B : ℝ} (hT : 0 < T)
    (h : ∀ f : (↥(box (2*n)) → A) → ℝ, (∀ x, |f x| ≤ T) →
      moment 1 (step v D n (cylinder v.fixed f)) ≤ B)
    (x : regular v.fixed) (hx : Supported (box (2*n)) x) :
    moment 1 (step v D n x) ≤ 2 * (moment 2 x ^ 2 / T) + B := by
  let S := box (2*n)
  let f := fun y => (source v.fixed).average S y x.val
  let g := cut T ∘ f
  let y := cylinder v.fixed g
  have h₀ : x = cylinder v.fixed f := by
    apply Subtype.ext
    exact hx.symm.trans ((source v.fixed).localize_apply _ _)
  have h₁ : x-y = cylinder v.fixed (fun z => f z - g z) := by
    rw [h₀]
    apply Subtype.ext
    change (Hilbert.tests v.q).expand S f - (Hilbert.tests v.q).expand S g =
      (Hilbert.tests v.q).expand S _
    simp only [Tests.expand,sub_smul,sum_sub_distrib]
  have h₂ : moment 1 (x-y) ≤ moment 2 x ^ 2 / T := by
    rw [h₁,Density.cylinder_one]
    have h₃ := Moment.two_le le_rfl (regular_moment x 2)
    refine le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) hT.le)
    rw [local_square v.fixed hx,sum_div]
    exact sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (cut_error hT (f z))
      ((source v.fixed).positive _ z).le).trans_eq (mul_div_assoc ..).symm
  have he : step v D n x = step v D n (x-y) + step v D n y := by rw [step_sub,sub_add_cancel]
  rw [he]
  exact (moment_add le_rfl ..).trans (add_le_add
    ((step_moment v le_rfl D n _).trans (mul_le_mul_of_nonneg_left h₂ zero_le_two))
    (h g (fun z => cut_size hT _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
