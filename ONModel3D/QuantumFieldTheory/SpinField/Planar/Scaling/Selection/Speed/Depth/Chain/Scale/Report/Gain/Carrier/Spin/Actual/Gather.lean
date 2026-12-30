module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sum of the translates in a block tracks the sum of their cell
states. For an even observable both symmetry projections act trivially
on the lattice, so the resulting state is the symmetric block step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw axialUnit Measured)
open Selection.Network.Eliminate (sampleMesh)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Thermal.Bond.Single (reciprocalScale)
open Recursion.Hop (spot hop spot_cell cell_read affine_cell cell_remote blockHop blockHop_apply
  evenHop evenHop_apply)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {p : RealTest}
    {S : LatticeFamily} {R : Spacing} {i : ℕ → ℕ} {m : ℕ}

private theorem outside_cell {e : Site} (he : e ∈ box m) (n : ℕ) (U : Ω → ℝ)
    (hU : DependsOn U (box (2*(width m*n)) : Set Site)ᶜ) :
    DependsOn (U ∘ θ (-(n • e))) (box (2*n) : Set Site)ᶜ := by
  intro σ τ hστ
  refine hU fun x hx => hστ (-(n • e)+x) (fun hy => hx ?_)
  have h : n*m+2*n ≤ 2*(width m*n) := by unfold width; nlinarith only [Nat.zero_le (n*m)]
  refine grid_cube he h ((mem_move_box ..).mpr ?_)
  rw [sub_eq_neg_add]
  exact mem_box_norm.mp hy

variable {hν : IsFreeBoundaryState betaChi ν} {s : Radial.System Q Δ}
    {X : ℕ → Ω → ℝ} {z : space Q Δ}
    (h : Tracks hν S s R i X z) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hj : Joint Q)
    (hi : Tendsto i atTop atTop) (hi₀ : ∀ n, 0 < i n) (hm : 8 ≤ width m)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh R (width m*i n))) atTop (𝓝 Q))

include h hS hp hw hQ hj hi hi₀ hm hl

theorem Tracks.cell {e : Site} (he : e ∈ box m) :
    Tracks hν S s R (fun n => width m*i n) (fun n => X n ∘ θ (i n • e))
      (hop s hj (spot m e) (Recursion.Hop.cell m) (spot_cell hm he) z) := by
  obtain ⟨hmem,hread⟩ := cell_read s hj R (spot_cell hm he) z
  refine h.reindex hj (fun n => Thermal.Bond.shift_preserves hν (i n • e))
    (fun n => (StatisticalMechanics.continuous_shift (-(i n • e))).measurable)
    (fun n σ => ?_) (fun n => outside_cell he (i n))
    (preserving s (R.val • spot m e) (Recursion.Hop.cell m))
    (preserving s (-(R.val • embed e)) (reciprocalScale (Recursion.Hop.cell m)))
    (affine_cell Δ R m e) (cell_remote Δ R hm he) (cell_realization hν hS hp hw hQ s hi hi₀ hl e)
    hmem hread
  rw [shift_shift,add_neg_cancel]
  exact funext fun y => congrArg σ (zero_add y)

theorem Tracks.gather :
    Tracks hν S s R (fun n => width m*i n) (fun n => Spin.gather (i n) m (X n))
      (blockHop s hj hm z) := by
  rw [blockHop_apply]
  have ht := Tracks.sum fun e : ↥(box m) => h.cell hS hp hw hQ hj hi hi₀ hm hl e.property
  refine ht.congr (fun n => gather_bounded _ _ (h.bounded n)) (.of_forall fun n => ?_)
  funext σ
  exact Finset.sum_coe_sort (box m) (fun e => X n (θ (i n • e) σ))

theorem Tracks.even_step (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hx : ∀ n, X n ∈ Even ν) :
    Tracks hν S s R (fun n => width m*i n)
      (fun n => fromWall (width m*i n) (Spin.gather (i n) m (X n))) (evenHop s hj ho hm z) := by
  have h₁ := (h.mean hS hj ho).congr h.bounded (.of_forall fun n => mean_fixed (hx n).1.1)
  have h₂ := h₁.gather hS hp hw hQ hj hi hi₀ hm hl
  have h₃ := (h₂.mean hS hj ho).congr h₂.bounded
    (.of_forall fun n => mean_fixed (Even.gather hν (hx n) (i n) m).1.1)
  rw [evenHop_apply]
  exact h₃.wall fun _ => by omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
