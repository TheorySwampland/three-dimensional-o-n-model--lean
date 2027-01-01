module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Align thick leg reports with the physical walls at the measured
short units of the template and the measured units of true legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

open Real
open Magnetic.Word.Geometry (Accurate site)

theorem radius_floor (R q : Spacing) (T : ℝ) :
    Wall.radius R T ((spacing T).val / q.val) = ⌊R.val * q.val⁻¹⌋₊ := by
  change ⌊R.val * (exp (-T) / q.val * exp T)⌋₊ = _
  rw [exp_neg,div_eq_mul_inv,mul_right_comm,inv_mul_cancel₀ (exp_pos _).ne',one_mul]

theorem floor_le {q : Spacing} (hρ : 64*ρ.val ≤ R.val)
    (hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 1)
    (h : Room m (j^N) (diameter ρ a)) (hR : R.val ≤ 1) :
    3 * (width L * diameter ρ a) ≤ 4 * ⌊R.val * q.val⁻¹⌋₊ := by
  have hw : 0 < (width L:ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  have hh := (abs_le.mp hq).1
  have hi : (a.2.1:ℝ)-1 ≤ q.val⁻¹ / width L := by linarith only [hh]
  rw [le_div_iff₀ hw] at hi
  have h₁ := mul_le_mul_of_nonneg_left (diameter_le ρ a) hw.le
  have h₂ := mul_le_mul_of_nonneg_right hρ (mul_nonneg (Nat.cast_nonneg (α := ℝ) a.2.1) hw.le)
  have h₃ := mul_le_mul_of_nonneg_left hi R.property.le
  have h₄ := mul_le_mul_of_nonneg_right hR hw.le
  have h₅ := mul_le_mul_of_nonneg_left (diameter_pos h) hw.le
  have h₆ : (1:ℝ) ≤ width L := Nat.one_le_cast.mpr (Block.width_pos _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,Nat.lt_floor_add_one (R.val * q.val⁻¹)]

def siteAt (R : Spacing) (T : ℝ) (B : ℕ) (t : F.Tone) (u : Cut.Atom (Contact.form t)) :=
  site R T B (scene t) u - Target.origin T B (scene t)

theorem leg_alignment {δ : ℝ} (hF : F.ratio.val = (B : ℝ))
    (ha : (spacing T).val * width L = (Signal.step F j).val)
    (ht : b.unit.val ≤ 1) (hu : Allowed u)
    (hc : Accurate R T δ B (scene t) u) (he : δ * unit B (scene t) u ≤ (Signal.step F j).val)
    (hρ : 64*ρ.val ≤ R.val) (hR : R.val ≤ 1)
    (h : Room m (j^N) (diameter ρ (point b t j u))) :
    Aligned L (diameter ρ (point b t j u))
      (Wall.radius R T ((spacing T).val / (Short.mesh R b.unit T B (scene t) u).val))
      (point b t j u).1 (siteAt R T B t u) := by
  rw [radius_floor]
  refine ⟨?_,floor_le hρ ?_ h hR⟩
  · rw [dist_comm,dist_eq_norm,point,Short.mark_eq _ _ _ _ hu]
    have hh := Target.offset_bound ha hc he
    rw [← hF] at hh
    exact hh
  rw [point_size _ _ hu]
  have hh := Target.ratio_error ht hc he ha
  rw [← hF] at hh
  exact hh

theorem leg_nominal {δ : ℝ} (hF : F.ratio.val = (B : ℝ))
    (ha : (spacing T).val * width L = (Signal.step F j).val)
    (ht : b.unit.val ≤ 1) (hu : Allowed u)
    (hc : Accurate R T δ B (scene t) u) (he : δ * unit B (scene t) u ≤ (Signal.step F j).val)
    (hρ : 64*ρ.val ≤ R.val) (hR : R.val ≤ 1)
    (h : Room m (j^N) (diameter ρ (point b t j u))) :
    Aligned L (diameter ρ (point b t j u))
      (Wall.radius R T (Short.size b.unit F.ratio.val (scene t) u))
      (point b t j u).1 (siteAt R T B t u) := by
  obtain ⟨h₁,h₂⟩ := leg_alignment hF ha ht hu hc he hρ hR h
  refine ⟨h₁,h₂.trans (Nat.mul_le_mul_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (exp_pos T).le) R.property.le)))⟩
  have hh := sub_nonneg.mp (Target.short_error ht hc).1
  rw [← hF] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
