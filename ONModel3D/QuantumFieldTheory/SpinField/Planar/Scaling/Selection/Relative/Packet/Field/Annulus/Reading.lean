module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair.Definition

/-! A bounded field observable strictly inside a ball determines
an actual radial vector at that radius. All norms below use the
same normalized probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le info_mono)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (flow)
open Stress (magneticExtension)
open scoped ENNReal

def region (r : Spacing) : Set (Point 2) := {x | Critical.Interaction.radius x < r.val}

structure Local (r : Spacing) (H : Field 2 → ℝ) : Prop where
  inside : Measurable[info (region r)] H
  bounded : ∃ C, ∀ ω, |H ω| ≤ C

variable {Q : FieldLaw 2} {Δ : ℝ} {H : Field 2 → ℝ} {r R t : Spacing}

theorem Local.measurable (h : Local r H) : Measurable H :=
  h.inside.mono (info_le _) le_rfl

theorem Local.mem (h : Local r H) (μ : FieldLaw 2) (p : ℝ≥0∞) :
    MemLp H p μ.toMeasure := by
  obtain ⟨C,hC⟩ := h.bounded
  exact MemLp.of_bound h.measurable.aestronglyMeasurable C
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hC ω))

theorem Local.enlarge (h : Local r H) (hr : r.val ≤ R.val) : Local R H :=
  ⟨h.inside.mono (info_mono fun _ hy => lt_of_lt_of_le hy hr) le_rfl,h.bounded⟩

theorem Local.inner (h : Local r H) (hr : r.val ≤ R.val/2) :
    Measurable[info (within 0 R.val)] H := by
  refine h.inside.mono (info_mono fun y hy => ?_) le_rfl
  change Critical.Interaction.radius (y - 0) ≤ _
  rw [sub_zero]
  exact le_trans (le_of_lt hy) hr

def Local.vector (h : Local r H) (s : Radial.System Q Δ) : Radial.interior Q 0 r :=
  ⟨(h.mem (normalizedLaw Q) 2).toLp H,Radial.support_lp s.regular
    (fun y hy => by rw [sub_zero]; exact hy) _ h.inside⟩

theorem Local.represents (h : Local r H) (s : Radial.System Q Δ) :
    (h.vector s).val =ᵐ[(normalizedLaw Q).toMeasure] H := (h.mem _ 2).coeFn_toLp

def Local.read (h : Local r H) (s : Radial.System Q Δ) : space Q Δ :=
  Radial.inward s 0 r (h.vector s)

theorem Local.read_norm (h : Local r H) (s : Radial.System Q Δ) :
    ‖h.read s‖ ≤ lpNorm H 2 (normalizedLaw Q).toMeasure := by
  refine (Radial.inward_norm s 0 r (h.vector s)).trans_eq ?_
  exact Lp.norm_toLp H (h.mem (normalizedLaw Q) 2)

theorem Local.nested (h : Local r H) (s : Radial.System Q Δ)
    (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) :
    let hr' : r.val ≤ R.val := by rw [hr]; exact mul_le_of_le_one_right R.property.le ht
    (h.enlarge hr').read s = flow (magneticExtension (normalizedKernel Q)) Δ t.val (h.read s) :=
  Radial.nested s 0 hr ht (h.vector s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
