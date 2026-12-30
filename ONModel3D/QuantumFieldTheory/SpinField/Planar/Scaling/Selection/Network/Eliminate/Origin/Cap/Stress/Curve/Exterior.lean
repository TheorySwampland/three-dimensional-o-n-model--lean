module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Insert
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Separated exterior windows stay separated under transport.
The entire transported support remains outside the stress slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve

open QFTInfra.Foundation QFTInfra.CFT Critical MeasureTheory Filter Metric
open scoped Topology ContDiff

open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Packing (sites)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Planar.Stress.Multiple.Expansion.Window (Block)

variable {R ρ t : ℝ} {u : Slots} {b : Block}
    {ι : Type} {A D : Planar.Stress.Multiple.Expansion.Window.Table ι}

open Planar.Stress.Insertion.Radial (inv_injective)

variable {Δ : ℝ}

structure Starts (R ρ : ℝ) (A : Planar.Stress.Multiple.Expansion.Window.Table ι) : Prop where
  compact : A.compact
  separate : Separate A
  outside : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → ρ*R < radius x ∧ x 0 ≠ 0

structure Present (R ρ : ℝ) (D : Planar.Stress.Multiple.Expansion.Window.Table ι) : Prop where
  compact : D.compact
  separate : Separate D
  outside : ∀ j k y, y ∈ tsupport ⇑((D.term j).f k) → ρ*R/2 < radius y

theorem transport_injective (S t : ℝ) : Function.Injective (Cap.transport S t) := by
  intro x y he
  unfold Cap.transport at he
  have ha : inversion x + offset S t = inversion y + offset S t := inv_injective he
  have hb : inversion x = inversion y := add_right_cancel ha
  exact inv_injective hb

theorem Starts.moved (h : Starts R ρ A) (hR : 0 < R) (hρ : 8192 < ρ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (Δ : ℝ) : Present R ρ (Cap.move A Δ (ρ*R) t) := by
  have hs := mul_pos (show 0 < ρ by linarith only [hρ]) hR
  refine ⟨move_compact A Δ _ h.compact h.outside t,?_,fun j k _ hy =>
    move_support A Δ _ h.compact h.outside hs ht j k hy⟩
  intro j k l hkl
  refine Set.disjoint_left.mpr fun _ hy hy' => ?_
  obtain ⟨x,hx,he⟩ := move_image A Δ _ h.compact h.outside t j k hy
  obtain ⟨x',hx',he'⟩ := move_image A Δ _ h.compact h.outside t j l hy'
  have heq : x = x' := transport_injective _ _ (he.trans he'.symm)
  exact Set.disjoint_left.mp (h.separate j k l hkl) hx (heq.symm ▸ hx')

theorem Starts.off (h : Starts R ρ A) (j : ι) {x : Config 2 (A.term j).n}
    (hx : x ∈ tsupport (Window.weight (A.term j))) (k : Fin (A.term j).n) : x k 0 ≠ 0 :=
  (h.outside j k _ (Window.weight_support (h.compact j) hx k)).2

theorem Starts.transport_free (h : Starts R ρ A) (hR : 0 < R) (hρ : 8192 < ρ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (j : ι) {x : Config 2 (A.term j).n}
    (hx : x ∈ tsupport (Window.weight (A.term j))) :
    Free₀ (128*R) (Cap.transport (ρ*R) t ∘ x) := by
  have hs := mul_pos (show 0 < ρ by linarith only [hρ]) hR
  have hm := Window.weight_support (h.compact j) hx
  refine ⟨(transport_injective _ _).comp (fun i k he => ?_),fun k => ?_⟩
  · by_contra hn
    exact Set.disjoint_left.mp (h.separate j i k hn) (hm i) (he.symm ▸ hm k)
  · show 10*(128*R) < ‖Cap.transport (ρ*R) t (x k)‖
    have h₁ : ρ*R/2 < 2 * ‖Cap.transport (ρ*R) t (x k)‖ :=
      (transport_radius _ hs ht (h.outside j k _ (hm k)).1 (h.off j hx k)).trans_le
        (Collision.Ring.radius_le_two_norm _)
    linarith only [h₁,mul_lt_mul_of_pos_right hρ hR,hR]

theorem Present.free (h : Present R ρ D) (hR : 0 < R) (hρ : 8192 < ρ)
    (j : ι) {x : Config 2 (D.term j).n} (hx : x ∈ tsupport (Window.weight (D.term j))) :
    Free₀ (128*R) x := Window.separate_free h.separate h.compact j hR hρ (h.outside j) x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end
