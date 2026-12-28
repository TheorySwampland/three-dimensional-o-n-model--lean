module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Deletion

/-!
# Independent free references for one grid color

The reference for a child of radius m has radius 128 m. The wall
comparison observes a box of radius 32 m, enough for every local
prediction in the child.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}

open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Surface (Updates)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost Family moved_inside cube_disjoint cost_inner)

abbrev Group (n m : ℕ) (c : Color) := {i : Index n m // color i = c}

def CostBound (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Cost betaChi (box (128*m)) (box (32*m)) (cubeWall (128*m)) C

theorem cost_exists (ht : Current.BoundedTwist) : ∃ L : ℝ, 0 < L ∧ CostBound L := by
  obtain ⟨L,hL,h⟩ := cost_inner ht
  refine ⟨L,hL,fun m hm => ?_⟩
  rw [show 128*m = 4*(32*m) by omega]
  exact h _ (by omega)

theorem updates (hn : 1 ≤ n) (o : Site) :
    Updates betaChi (move o (box (2*n))) (reference n o) := by
  have h : neighborhood (move o (box (2*n))) ⊆ move o (box (128*n)) :=
    (Prediction.surround o _).trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  exact (Relay.FreeExterior.finite (Finset.Subset.refl _) XY.aligned).region h _ (Finset.Subset.refl _)

theorem rooms (hm : 1 ≤ m) (hn : 3*m ≤ n) (o : Site) (i : Index n m) :
    move (center o i) (box (128*m)) ⊆ move o (box (128*n)) :=
  contents (center_mem hm o i) (by omega)

theorem family (hm : 1 ≤ m) (hn : 3*m ≤ n) (o : Site) (c : Color) :
    Family (move o (box (128*n)))
      (fun i : Group n m c => move (center o i.val) (box (128*m)))
      (fun i => move (center o i.val) (box (32*m)))
      (fun i => move (center o i.val) (cubeWall (128*m))) where
  contains i := rooms hm hn _ _
  separated i j hij := disjoint hm (fun e => hij (Subtype.ext e)) (i.property.trans j.property.symm)
  observed _ := Prediction.move_inside (by rw [Prediction.gap_self]; omega)
  boundary _ := Finset.map_subset_map.mpr Finset.sdiff_subset
  disjoint _ := by
    rw [show 128*m = 4*(32*m) by omega]
    exact (Finset.disjoint_map _).mpr (cube_disjoint (by omega))
  inside _ := Finset.inter_subset_left.trans (moved_inside _ (by omega))

theorem free_integral {V : Finset Site} {f : SpinConfiguration 2 → ℝ}
    (hc : Continuous f) (hl : DependsOn f (V : Set Site)) :
    (∫ σ, f σ ∂(XY.freeLaw betaChi V).toMeasure) =
      ∫ σ, f σ ∂(volumeLaw betaChi V 0 (exterior 0)).toMeasure :=
  Relay.Collar.switch_exterior hc hl _ _

theorem product (hm : 1 ≤ m) (hn : 3*m ≤ n) (hC : 0 < C) (h : CostBound C)
    (o : Site) (c : Color) (F : Group n m c → SpinConfiguration 2 → ℝ)
    (hf : ∀ i, Continuous (F i)) (hp : ∀ i σ, 0 ≤ F i σ)
    (hl : ∀ i, DependsOn (F i) (move (center o i.val) (box (32*m)) : Set Site)) :
    (∫ σ, ∏ i, F i σ ∂(reference n o).toMeasure) ≤
      C ^ Fintype.card (Group n m c) *
        ∏ i, ∫ σ, F i σ ∂(reference m (center o i.val)).toMeasure := by
  let g := family hm hn o c
  have ho : o ∈ move o (box (128*n)) :=
    Prediction.gap_le.mp ((Prediction.gap_self _).le.trans (Nat.zero_le _))
  have ht := g.estimate betaChi_pos.le ⟨o,ho⟩ (C := fun _ => C)
    (fun _ => hC) (fun _ => (h m hm).move_by _) hf hp hl
  have hc : Continuous (fun σ => ∏ i, F i σ) := continuous_finsetProd _ fun i _ => hf i
  have he (i) : DependsOn (F i) (move (center o i.val) (box (128*m)) : Set Site) :=
    (hl i).mono (Finset.coe_subset.mpr (g.observed i))
  have hd : DependsOn (fun σ => ∏ i, F i σ) (move o (box (128*n)) : Set Site) :=
    fun _ _ e => Finset.prod_congr rfl fun i _ =>
      he i fun x hx => e x (g.contains i hx)
  rw [reference,free_integral hc hd]
  simp only [reference,fun i => free_integral (hf i) (he i)]
  simpa only [Finset.prod_const,Finset.card_univ] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
