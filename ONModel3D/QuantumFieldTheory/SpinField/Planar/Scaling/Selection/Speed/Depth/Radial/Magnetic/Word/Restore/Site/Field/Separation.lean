module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round both endpoints without losing the sixteen-fold separation needed
for the simultaneous annular estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (Point radius Config)
open Network.Diagram (radius_triangle radius_distance_comm)
open Seed (Stencil)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Survey (Index)
open scoped Classical Topology

variable {m j n g : ℕ} {x y : Point 2} {D R C ε : ℝ}

variable {u v : Point 2} {D' R' : ℝ}

theorem radius_scale {a : Signal.Mark} (hg : 0 < g)
    (hn : (a.2.1 : ℕ) = ⌊D⌋₊) (hD : 0 ≤ D) :
    64 * g * scale m g a ≤ D := by
  have he : denominator m g * scale m g a = (⌊D⌋₊:ℝ) := by
    change denominator m g * ((a.2.1:ℝ) / denominator m g) = _
    rw [hn,mul_div_cancel₀ _ (denominator_pos m hg).ne']
  refine le_trans ?_ (he.trans_le (Nat.floor_le hD))
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast width_pos m))
    (by unfold scale; positivity)

theorem separated (he : 0 ≤ ε) (hε : 16 ≤ (g:ℝ)*ε)
    (ha : 64*g*R ≤ D) (hb : 64*g*R' ≤ D')
    (hr : 128 ≤ R) (hr' : 128 ≤ R')
    (hx : radius (x-u) ≤ 2) (hy : radius (y-v) ≤ 2)
    (hd : ε * (D+D') < radius (x-y)) :
    16 * (R+R') ≤ radius (u-v) := by
  have h₁ : ε * (64*g*R + 64*g*R') ≤ radius (x-y) :=
    (mul_le_mul_of_nonneg_left (add_le_add ha hb) he).trans hd.le
  have h₂ := mul_le_mul_of_nonneg_right hε (by linarith only [hr,hr'] : 0 ≤ R+R')
  linarith only [h₁,h₂,hr,hr',hx,hy,radius_triangle x u y,radius_triangle u v y,
    radius_distance_comm y v]

theorem placement {I : Type} {a : I → Signal.Mark} {z : I → Point 2} {d : I → ℝ}
    (hg : 0 < g) (he : 0 ≤ ε) (hε : 16 ≤ (g:ℝ)*ε)
    (hD : ∀ i, 0 < d i) (hn : ∀ i, (a i).2.1 = ⌊d i⌋₊)
    (hr : ∀ i, 128 ≤ scale m g (a i)) (hx : ∀ i, radius (z i - center (a i)) ≤ 2)
    (hd : ∀ i k, i ≠ k → ε * (d i+d k) < radius (z i-z k))
    {r : Spacing} (hs : r.val ≤ 1) : Product.Placement m g a z r := by
  refine ⟨hs,fun i => (by norm_num : (64:ℝ) ≤ 128).trans (hr i),hx,?_⟩
  intro i k hik
  exact separated he hε (radius_scale hg (hn i) (hD i).le)
    (radius_scale hg (hn k) (hD k).le) (hr i) (hr k) (hx i) (hx k) (hd i k hik)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
