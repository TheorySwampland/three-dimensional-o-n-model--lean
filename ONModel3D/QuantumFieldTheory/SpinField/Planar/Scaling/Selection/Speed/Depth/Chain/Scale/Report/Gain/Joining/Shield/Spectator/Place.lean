module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common face is either outside the whole forest or inside one chain. At finite spacing its observation avoids exactly the child interiors resampled at that face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

def target (p : Option (Chain s)) : Option (Branch s) := p.map Sum.inr

structure Place (R : Spacing) (A : ℝ) (B : ℕ) (x : Data s)
    (p : Option (Chain s)) (O : Set (Point 2)) : Prop where
  inside : ∀ i, target p = some i → ∀ y ∈ O,
    dist y (Diagram.center x (first i)) ≤ R.val * size B x (first i) / 2
  away : ∀ i ∈ Forest.children A B x univ (target p), ∀ y ∈ O,
    2 * size B x (last i) ≤ dist y (Diagram.center x (first i))

theorem physical_dist (b : Spacing) (v u : Site) :
    dist (position b v) (position b u) = b.val * ‖v-u‖ := by
  rw [dist_eq_norm,← position_sub]
  exact norm_sample_site _ _

variable (g : Place R A B x p O)

include h g in
theorem in_parent {i : Branch s} (hi : target p = some i)
    {v : Site} (hv : position (spacing T) v ∈ O) :
    -anchor T x i + v ∈ box (entry R T B x i) := by
  rw [add_comm,← sub_eq_add_neg,mem_box_norm]
  have hh := dist_triangle (position (spacing T) v) (Diagram.center x (first i))
    (position (spacing T) (anchor T x i))
  rw [physical_dist,dist_comm (Diagram.center x (first i))] at hh
  have ha : dist (position (spacing T) (anchor T x i)) (Diagram.center x (first i)) ≤
      (spacing T).val := Collision.rounded_dist ..
  have hb := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.large i)) (spacing T).property.le
  rw [Nat.cast_ofNat] at hb
  apply (mul_le_mul_iff_right₀ (spacing T).property).mp
  linarith only [g.inside i hi _ hv,hh,ha,le_entry R T B x i,hb,show 0 < (spacing T).val from (spacing T).property]

include h g in
theorem off_child {i : Branch s} (hi : i ∈ Forest.children A B x univ (target p))
    {v : Site} (hv : position (spacing T) v ∈ O) :
    v ∉ move (anchor T x i) (box (exitAt R T B x i - 1)) := by
  intro hz
  have hn : ‖v - anchor T x i‖ ≤ (exitAt R T B x i : ℝ) - 1 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    change ‖anchor T x i + u - anchor T x i‖ ≤ _
    rw [add_sub_cancel_left,← Nat.cast_one (R := ℝ),← Nat.cast_sub (h.exit_pos i)]
    exact mem_box_norm.mp hu
  have hh := dist_triangle (position (spacing T) v) (position (spacing T) (anchor T x i))
    (Diagram.center x (first i))
  rw [physical_dist] at hh
  have ha : dist (position (spacing T) (anchor T x i)) (Diagram.center x (first i)) ≤
      (spacing T).val := Collision.rounded_dist ..
  linarith only [g.away i hi _ hv,hh,ha,mul_le_mul_of_nonneg_left hn (spacing T).property.le,
    h.last_le i,Diagram.positive (Nat.cast_pos.mpr h.pos) x (last i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
