module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the physical separation of two atoms with the distance
between their perturbed lattice markings. The two reference units
are paid with the original separation constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene loc unit Allowed Apart)
open TreeJet.Layout (point chart diameter field)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {m j g : ℕ} {ε : ℝ}
    {t : F.Tone} {u v : Cut.Atom (Contact.form t)} {p q : Signal.Mark} {ρ : Spacing}
    (hp : Nearby (point b t j u) p) (hq : Nearby (point b t j v) q)
    (hu : Allowed u) (hv : Allowed v) (ha : Apart F.ratio.val ε (scene t) u v)
    (hb : b.unit.val ≤ 1)

include hp hq hu hv ha

theorem distance :
    ε * (unit F.ratio.val (scene t) u + unit F.ratio.val (scene t) v) <
      (Signal.step F j).val * (2 * ‖p.1-q.1‖ + 12) := by
  let x := loc F.ratio.val (scene t) u
  let y := loc F.ratio.val (scene t) v
  refine ha.trans_le ((Collision.Ring.radius_le_two_norm (x-y)).trans ?_)
  rw [← dist_eq_norm]
  have h₁ := hp.chart_bound hu
  rw [dist_comm] at h₁
  linarith only [h₁,hq.chart_bound hv,dist_triangle x (chart t j p.1) y,
    dist_triangle (chart t j p.1) (chart t j q.1) y,Layout.chart_dist t j p.1 q.1]

include hb

theorem spaced (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (h₁ : g ≤ p.2.1) (h₂ : g ≤ q.2.1) :
    4 * (p.2.1 + (q.2.1:ℝ)) < g * ‖p.1-q.1‖ := by
  let d := (Signal.step F j).val
  let n := (p.2.1:ℝ) + q.2.1
  have hd : 0 < (Signal.step F j).val := (Signal.step F j).property
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have he : 0 ≤ (g:ℝ)*ε := (by norm_num : (0:ℝ) ≤ 16).trans hε
  have hs : d * n ≤ unit F.ratio.val (scene t) u + unit F.ratio.val (scene t) v := by
    rw [show d*n = d*p.2.1+d*q.2.1 from mul_add ..]
    exact add_le_add (hp.unit_bound hu hb) (hq.unit_bound hv hb)
  have h₃ : 16 * n < (g:ℝ) * (2 * ‖p.1-q.1‖ + 12) := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    linarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ d*n by unfold d n; exact mul_nonneg hd.le (by positivity)),
      mul_le_mul_of_nonneg_left hs he,
      mul_lt_mul_of_pos_left (distance hp hq hu hv ha) hg']
  unfold n at h₃
  linarith only [h₃,(Nat.cast_le (α := ℝ)).mpr h₁,(Nat.cast_le (α := ℝ)).mpr h₂,hg']

theorem fields (hρ : 2*ρ.val ≤ ε)
    (h : Layout.Placed m 1 j (diameter ρ p) p.1)
    (h' : Layout.Placed m 1 j (diameter ρ q) q.1) :
    Disjoint (field m 1 ρ j p) (field m 1 ρ j q) := by
  refine Finset.disjoint_left.mpr fun y hy hz => ?_
  have h₁ := hp.field_bound hu hb h hy
  have h₂ := hq.field_bound hv hb h' hz
  have hn := mul_le_mul_of_nonneg_right hρ (add_nonneg
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) u).le
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) v).le)
  apply ha.not_ge
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  rw [← dist_eq_norm]
  rw [dist_comm] at h₁
  linarith only [hn,h₁,h₂,dist_triangle (loc F.ratio.val (scene t) u) (chart t j y)
    (loc F.ratio.val (scene t) v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
