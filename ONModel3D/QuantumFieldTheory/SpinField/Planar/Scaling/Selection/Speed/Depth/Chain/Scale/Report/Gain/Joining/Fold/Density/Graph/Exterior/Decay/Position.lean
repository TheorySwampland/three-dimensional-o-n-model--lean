module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round a fixed interior pattern in its own units and preserve the separation between reporting annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

open Stress (position)
open TreeJet.Layout (position_dist rounded_norm)

def scale (a g : Spacing) : ℝ := g.val / a.val

def diameter (a g : Spacing) : ℕ := ⌈16 * scale a g⌉₊

theorem scale_pos (a g : Spacing) : 0 < scale a g := div_pos g.property a.property

theorem scaled (a g : Spacing) : a.val * scale a g = g.val := by
  rw [mul_comm,scale,div_mul_cancel₀ _ a.property.ne']

theorem length (a g : Spacing) (F : Frame κ) :
    (unit F a g:ℝ) ≤ scale a g * F.ends.unit.val ∧
    scale a g * F.ends.unit.val < (unit F a g:ℝ) + 1 := by
  have he : scale a g * F.ends.unit.val = g.val * F.ends.unit.val / a.val :=
    div_mul_eq_mul_div ..
  rw [he]
  exact ⟨Nat.floor_le (div_nonneg (mul_nonneg g.property.le F.ends.unit.property.le)
    a.property.le),Nat.lt_floor_add_one _⟩

theorem diameter_bound (h : 1 ≤ scale a g) :
    16*scale a g ≤ (diameter a g:ℝ) ∧ (diameter a g:ℝ) ≤ 17*scale a g := by
  have hp := scale_pos a g
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*scale a g)).le.trans
    (by linarith only [h])⟩

theorem placed (hf : Flow.Fit F) (a g : Spacing) (i : Fin F.ends.count)
    (u : Fin (F.ends.inner i).size) :
    ‖sites F a g i u‖ ≤ scale a g / 2 + 1 := by
  let z := g.val • (F.ends.inner i).point u
  have hd : dist (position a (Collision.cell a z)) z ≤ a.val := Collision.rounded_dist a z
  have hz : ‖z‖ ≤ g.val*(1/2) := (Collision.norm_le_radius z).trans
    ((Stress.Geometry.radius_smul g.property.le _).trans_le
      (mul_le_mul_of_nonneg_left (hf.low i u).le g.property.le))
  change ‖Collision.cell a z‖ ≤ _
  apply (mul_le_mul_iff_right₀ a.property).mp
  rw [← rounded_norm,mul_add,mul_one,← mul_div_assoc,scaled]
  rw [dist_eq_norm] at hd
  linarith only [hd,hz,norm_le_norm_sub_add (position a (Collision.cell a z)) z]

theorem apart (hf : Flow.Fit F) (hd : 1 ≤ unit F a g) (i : Fin F.ends.count) :
    Pairwise fun u v => (unit F a g:ℝ)/16 < ‖sites F a g i u-sites F a g i v‖ := by
  intro u v huv
  let x := g.val • (F.ends.inner i).point u
  let y := g.val • (F.ends.inner i).point v
  have h₁ : dist x (position a (Collision.cell a x)) ≤ a.val :=
    (dist_comm ..).trans_le (Collision.rounded_dist a x)
  have h₂ : dist (position a (Collision.cell a y)) y ≤ a.val := Collision.rounded_dist a y
  have he := dist_triangle4 x (position a (Collision.cell a x)) (position a (Collision.cell a y)) y
  rw [position_dist] at he
  have hs : 2*(F.protect*F.ends.unit.val) < 2*‖(F.ends.inner i).point u-(F.ends.inner i).point v‖ :=
    (hf.inner i u v huv).trans_le (Collision.Ring.radius_le_two_norm _)
  have hxy : dist x y = g.val * ‖(F.ends.inner i).point u - (F.ends.inner i).point v‖ := by
    rw [dist_eq_norm,show x-y = _ from (smul_sub g.val _ _).symm,norm_smul_of_nonneg g.property.le]
  have hh : 4*a.val * unit F a g < dist x y := by
    have hu' := (mul_le_mul_of_nonneg_left (length a g F).1 a.property.le)
    rw [← mul_assoc,scaled] at hu'
    rw [hxy]
    linarith only [hu',mul_lt_mul_of_pos_left hs g.property,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf.protect
        F.ends.unit.property.le) g.property.le,mul_pos g.property F.ends.unit.property]
  change (unit F a g:ℝ)/16 < ‖Collision.cell a x - Collision.cell a y‖
  have hu : 4*(unit F a g:ℝ) < 1+‖Collision.cell a x - Collision.cell a y‖+1 := by
    apply (mul_lt_mul_iff_right₀ a.property).mp
    rw [mul_add,mul_add,mul_one,← mul_assoc,mul_comm a.val (4:ℝ)]
    exact hh.trans_le (he.trans (add_le_add (add_le_add h₁ le_rfl) h₂))
  linarith only [hu,Nat.one_le_cast (α := ℝ) |>.mpr hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
