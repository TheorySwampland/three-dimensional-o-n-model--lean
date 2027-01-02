module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Correspondence
import Mathlib.Tactic.Linarith

/-! A mark at distance at most two from the measured mark is at
most three lattice spacings from its continuous location. Its
integer reference is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene loc unit Allowed)
open TreeJet.Layout (point chart diameter field)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {m j : ℕ}
    {t : F.Tone} {u : Cut.Atom (Contact.form t)} {p q : Signal.Mark} {ρ : Spacing}

theorem Nearby.size (h : Nearby p q) : q.2.1 = p.2.1 := (congrArg Prod.fst h.1).symm

theorem Nearby.diameter (h : Nearby p q) (ρ : Spacing) :
    Layout.diameter ρ q = Layout.diameter ρ p := by
  rw [Layout.diameter,Layout.diameter,h.size]

variable (h : Nearby (point b t j u) q) (hu : Allowed u)

include h hu

theorem Nearby.chart_bound : dist (chart t j q.1) (loc F.ratio.val (scene t) u) ≤
    3 * (Signal.step F j).val := by
  refine (dist_triangle _ (chart t j (point b t j u).1) _).trans ?_
  rw [Layout.chart_dist,norm_sub_rev]
  have hd := mul_le_mul_of_nonneg_left h.2 (Signal.step F j).property.le
  linarith only [hd,Layout.point_error b j hu]

theorem Nearby.unit_bound (hb : b.unit.val ≤ 1) :
    (Signal.step F j).val * q.2.1 ≤ unit F.ratio.val (scene t) u := by
  rw [h.size,Layout.point_size _ _ hu]
  refine le_trans ?_ (Short.comparison b.unit hb F.ratio.property (scene t) u).2
  rw [mul_comm,← le_div_iff₀ (Signal.step F j).property]
  have hp : 0 < Short.size b.unit F.ratio.val (scene t) u := by
    rw [← Short.size_eq b.unit F.ratio.property (scene t) u]
    exact (Cut.label b.unit F.ratio.val F.ratio.property (scene t) u).2.1.property
  exact Nat.floor_le (div_pos hp (Signal.step F j).property).le

theorem Nearby.field_bound {x : Site} (hb : b.unit.val ≤ 1)
    (hp : Layout.Placed m 1 j (Layout.diameter ρ q) q.1)
    (hx : x ∈ field m 1 ρ j q) :
    dist (chart t j x) (loc F.ratio.val (scene t) u) ≤
      ρ.val * unit F.ratio.val (scene t) u := by
  refine (dist_triangle _ (chart t j q.1) _).trans ?_
  rw [Layout.chart_dist]
  have ha : 0 < (Signal.step F j).val := (Signal.step F j).property
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp.room.minimum) ha.le
  rw [Nat.cast_ofNat] at hn
  have he := mul_le_mul_of_nonneg_left (hp.room.limit hx) ha.le
  have hw := Layout.sensor_width b j ρ hu
  rw [← h.diameter] at hw
  have hs := mul_le_mul_of_nonneg_left
    (Short.comparison b.unit hb F.ratio.property (scene t) u).2 ρ.property.le
  rw [← mul_div_assoc] at he
  linarith only [hn,he,hw,hs,h.chart_bound hu,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
