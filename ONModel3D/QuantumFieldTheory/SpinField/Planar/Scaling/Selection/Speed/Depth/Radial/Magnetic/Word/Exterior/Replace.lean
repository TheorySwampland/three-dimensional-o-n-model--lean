module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Factor

/-! Test the signed coefficient against a polynomially growing
family while replacing either regional exponential by the finite
one. The two replacements use exactly the same local field. -/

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

open Reference.Action
open Reference.LocalTest renaming Density → Tilt
open Insertion (supported_boltzmann)
variable {r : ℕ} (s : Setup v r) (d : Fin r →₀ ℕ)

open Module MvPowerSeries
open Letter.Center (reading)
local notation "J" => Fin r →₀ ℕ

def shell (D : ℕ) := lift (fun d => Dual.transpose (multiply ((negative s D).entry d)))
  s.dynamics.Q

theorem fixed_family : Family v (fun _ x => ‖term d s.dynamics.Q x‖) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := Letter.Period.Local.Control.coefficient s d
  exact ⟨k,p,hp,C,hC,0,fun _ x => by simp only [stageWeight,pow_zero,mul_one]; exact h x⟩

theorem product_error {L : ℕ → Dual ℝ (regular v.fixed)}
    (h : Family v (fun D x => ‖L D x‖))
    {u w : ℕ → regular v.fixed} (hu : Tame v u) (hw : Tame v w) (huw : Close u w)
    (hf : Tame v f) :
    Fast (fun D => L D (times (u D) (f D)) - L D (times (w D) (f D))) := by
  simp only [← map_sub]
  exact family_fast (L := fun D => L D) h ((hu.mul hf).sub (hw.mul hf))
    (huw.product (.refl _) hu.moderate hf.moderate)

theorem shell_error (hf : Tame v f) :
    Fast (fun D => term d (law s D) (f D) - term d (shell s D) (f D)) := by
  simp only [law,shell,lift_term,LinearMap.sum_apply,← sum_sub_distrib]
  refine Fast.sum (s := HasAntidiagonal.antidiagonal d)
    (F := fun b D => term b.2 s.dynamics.Q (times ((reverseFactor s D).entry b.1) (f D)) -
      term b.2 s.dynamics.Q (times ((negative s D).entry b.1) (f D))) ?_
  exact fun b _ => product_error (L := fun _ => term b.2 s.dynamics.Q) (fixed_family s b.2)
    (tame_reverse s b.1) (negative_size s b.1) (negative_close s b.1) hf

theorem exchange (h : Protect v) (hf : Tame v f) (hs : ∀ D, Supported (box (2*D)) (f D))
    (e : J) :
    Fast (fun D => term d (law s D) (times ((factor s D).entry e) (f D)) -
      term d (shell s D) (Exterior.projection v D D (times ((positive s D).entry e) (f D)))) := by
  have ha := product_error (L := fun D => term d (law s D)) (family s d)
    (tame_factor s e) (positive_size s e) (positive_close s e) hf
  have ht := (positive_size s e).mul hf
  have hb := approximate s d h ht (fun D => (positive_local s e D).times (hs D))
  have hc := shell_error s d ht.projected
  simpa only [sub_add_sub_cancel] using (ha.add hb).add hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
