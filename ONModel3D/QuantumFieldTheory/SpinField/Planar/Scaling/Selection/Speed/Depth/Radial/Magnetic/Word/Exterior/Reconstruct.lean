module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Replace

/-! A bounded input on the common window has a signed reading
given, to every power of its diameter, by a finite tilt followed by
ordinary exterior conditioning and the exterior signed table. -/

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

def projected (D : ℕ) (x : regular v.fixed) :=
  ofFn fun e : J => Exterior.projection v D D (times ((positive s D).entry e) x)

def reconstruction (D : ℕ) (x : regular v.fixed) := reading (shell s D) (projected s D x)

theorem original_coeff (D : ℕ) (x : regular v.fixed) :
    term d s.dynamics.Q x =
      ∑ b ∈ HasAntidiagonal.antidiagonal d,
        term b.1 (law s D) (times ((factor s D).entry b.2) x) := by
  have h := congrArg (coeff d) (original s D (embed x))
  simp only [reading,value_embed] at h
  simp only [value_coeff,Reference.LocalTest.Density.reading,operate,lift_embed] at h
  exact h.symm

theorem reconstruction_coeff (D : ℕ) (x : regular v.fixed) :
    coeff d (reconstruction s D x) =
      ∑ b ∈ HasAntidiagonal.antidiagonal d, term b.1 (shell s D)
        (Exterior.projection v D D (times ((positive s D).entry b.2) x)) := by
  rw [reconstruction,reading,value_coeff]
  rfl

theorem reconstruct (h : Protect v) (hf : Tame v f)
    (hs : ∀ D, Supported (box (2*D)) (f D)) :
    Fast (fun D => term d s.dynamics.Q (f D) - coeff d (reconstruction s D (f D))) := by
  simp only [fun D => original_coeff s d D (f D),reconstruction_coeff,← sum_sub_distrib]
  exact Fast.sum (s := HasAntidiagonal.antidiagonal d)
    (F := fun b D => term b.1 (law s D) (times ((factor s D).entry b.2) (f D)) -
      term b.1 (shell s D) (Exterior.projection v D D (times ((positive s D).entry b.2) (f D))))
    (fun b _ => exchange s b.1 h hf hs b.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
