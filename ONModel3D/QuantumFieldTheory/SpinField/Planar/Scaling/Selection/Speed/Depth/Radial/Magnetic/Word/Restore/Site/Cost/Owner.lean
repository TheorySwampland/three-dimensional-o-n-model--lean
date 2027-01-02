module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A short reference distance is bounded below by the fixed short-unit factor times its branch scale. Rounding therefore keeps each survey ball close to an original item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost

open Critical Network
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open Network.Diagram (radius_triangle radius_distance_comm)
open Magnetic.Word.Geometry (scene Ready)
open Network.Flow.Mark (Book)
open Seed (Stencil)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {w : Contact.Words t}
    {m g j : ℕ} {ε a : ℝ}

def factor (m g : ℕ) (τ : Spacing) := 2*denominator m g / τ.val

theorem factor_pos (m : ℕ) (hg : 0 < g) (τ : Spacing) : 0 < factor m g τ :=
  div_pos (mul_pos zero_lt_two (denominator_pos m hg)) τ.property

theorem distances (hg : 0 < g) {u : Signal.Mark} {D : ℝ}
    (hh : 128 ≤ scale m g u) (hn : u.2.1 = ⌊D⌋₊) (hd : 0 ≤ D) :
    scale m g u ≤ D ∧ D ≤ (2*denominator m g) * scale m g u := by
  have h : scale m g u ≤ D :=
    (le_mul_of_one_le_left (by linarith only [hh]) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (by exact_mod_cast hg))).trans (radius_scale hg hn hd)
  exact ⟨h,(floor_scale u hg hn (by linarith only [hh,h])).2⟩

theorem owns (τ : Spacing) (hτ : τ.val ≤ 1) (hg : 0 < g) (ha : 0 < a)
    {p : Cut.Atom (Contact.form t)} (hp : Geometry.Allowed p)
    {u : Signal.Mark} (hh : 128 ≤ scale m g u)
    (hf : u.2.1 = ⌊a * Short.size τ F.ratio.val (scene t) p⌋₊)
    (hz : radius (a • Signal.place F.ratio.val (scene t) p - center u) ≤ 2) :
    scale m g u ≤ a*F.period ∧
      ∃ i, start t a i ≤ (4*factor m g τ+1)*scale m g u ∧
        radius (center u - origin t a (Signal.shift F.ratio.val (scene t)) i) ≤
          (4*factor m g τ+1)*scale m g u := by
  let U := Geometry.unit F.ratio.val (scene t) p
  obtain ⟨i,hi,_,hl⟩ := Geometry.item t p hp
  obtain ⟨h₁,h₂⟩ := Short.comparison τ hτ F.ratio.property (scene t) p
  have hp₀ : 0 < U := Geometry.unit_pos F.ratio.property _ _
  obtain ⟨hs,hd⟩ := distances hg hh hf (mul_nonneg ha.le
    ((mul_nonneg hp₀.le τ.property.le).trans h₁))
  have hx : a*U ≤ factor m g τ * scale m g u := by
    rw [factor,div_mul_eq_mul_div,le_div_iff₀ τ.property,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ ha.le).trans hd
  have h₃ : 0 ≤ a*U := (mul_pos ha hp₀).le
  let x := a • Signal.place F.ratio.val (scene t) p
  let y := origin t a (Signal.shift F.ratio.val (scene t)) i
  have hy : radius (x-y) ≤ 4 * (a*U) := by
    unfold x y origin Signal.place
    rw [← smul_sub,sub_sub_sub_cancel_right,radius_smul ha.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl ha.le
  refine ⟨hs.trans (mul_le_mul_of_nonneg_left (h₂.trans (Geometry.limits t p hp).2) ha.le),
    i,?_,?_⟩
  · have hi' : start t a i ≤ a*U := mul_le_mul_of_nonneg_left hi ha.le
    linarith only [hi',hx,h₃,hh]
  rw [radius_distance_comm] at hz
  linarith only [radius_triangle (center u) x y,hy,hz,hx,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost
end
