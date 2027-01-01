module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The small physical wall of each terminal leg misses the true inputs
of every thick observation, including its own. -/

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

open Survey (Index legRegion)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
variable {w : Words t} {ε : ℝ}
local notation "M" => marks b t j w
local notation "thick" => sensor m N ρ j
local notation "thin" => Survey.shell m g (thickness 4 j)

theorem radius_fit (h : Room m (j^N) (diameter ρ (point b t j u)))
    (hg : 128 ≤ g * ρ.val) (hh : 40 ≤ thickness 4 j)
    (ha : width m * (g * thickness 4 j) ≤ (point b t j u).2.1)
    (hu : Allowed u) (he : (spacing T).val * width L = (Signal.step F j).val) :
    4 * Survey.span m g (thickness 4 j) (point b t j u) L ≤
    Wall.radius ρ T (Short.size b.unit F.ratio.val (scene t) u) := by
  apply span_le_radius h hg hh ha
  rw [point_size b j hu,← he]
  have hv : 0 < Short.size b.unit F.ratio.val (scene t) u := by
    rw [← Short.size_eq b.unit F.ratio.property]
    exact (Cut.label b.unit F.ratio.val F.ratio.property (scene t) u).2.1.property
  rw [← le_div_iff₀ (Nat.cast_pos.mpr (Block.width_pos L))]
  refine (Nat.floor_le (div_nonneg hv.le (mul_nonneg (spacing T).property.le
    (Nat.cast_nonneg _)))).trans ?_
  rw [div_mul_eq_div_div,show (spacing T).val = (Real.exp T)⁻¹ from Real.exp_neg T,div_inv_eq_mul]

theorem central_field : central m N ρ j a ⊆ field m N ρ j a := by
  intro x hx
  unfold central inner at hx
  unfold field outer
  rw [Block.mem_move_box] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _))

namespace Schedule

variable (h : Schedule m N R ρ b t j) (hw : Ready ε t j w)
    (hc : Meet.Mixing.Interior K) (hρ : 2*ρ.val ≤ ε) (hb : b.unit.val ≤ 1)
include h hw hc hρ hb

theorem hidden_all (l n : Index M) :
    Disjoint (legRegion K thick ((M).get l)) (central m N ρ j ((M).get n)) := by
  by_cases he : l = n
  · subst n
    exact disjoint_left.mpr fun x hx => (inputs_sides hc (show
      x ∈ inputs K (j^N) (diameter ρ ((M).get l)) ((M).get l).1 from hx)).2
  exact (h.remote hw hc hρ hb he).mono_right central_field

theorem disjoint_all (hg : 32 ≤ g * ρ.val) (hp : Contact.Parcel m g k j K M)
    (l n : Index M) :
    Disjoint (legRegion K thick ((M).get l)) (legRegion K thin ((M).get n)) :=
  (h.hidden_all hw hc hρ hb l n).mono_right (h.hidden hw hc hg hp n)

theorem outside_all (hg : 128 ≤ g * ρ.val) (hh : 40 ≤ thickness 4 j)
    (hp : Contact.Parcel m g k j K M) (l n : Index M)
    {y : Site} (hy : dist (center 0 L ((M).get n).1) y ≤ 10*(width L:ℝ)) :
    Disjoint (region 0 L (legRegion K thick ((M).get l)))
      (StatisticalMechanics.move y (box (4 * Survey.span m g (thickness 4 j) ((M).get n) L))) := by
  refine disjoint_left.mpr fun x hx hz =>
    disjoint_left.mp (h.hidden_all hw hc hρ hb l n) (Block.mem_region.mp hx) ?_
  exact Block.mem_region.mp (span_inside (h.indexed hw n).room hg hh
    (hp.gaps.2.2.2 n).1 hy (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hz)))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
