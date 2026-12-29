module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall

/-!
# Independent free references for one grid color across the band

The reference for a child of radius m has radius 128 m. The wall
comparison observes a box of radius 32 m, enough for every local
prediction in the child.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Spatial (Group Color center family)
open scoped Topology

variable {m n : ℕ} {C : ℝ}

open LayerBridge.Surface (Updates)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost heatedPinning)

def CostBound (b : Length.Band) (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Cost b (box (128*m)) (box (32*m)) (cubeWall (128*m)) C

theorem cost_exists (ht : Current.BoundedTwist) : ∃ L : ℝ, 0 < L ∧ ∀ b : Length.Band, CostBound b L := by
  obtain ⟨L,hL,h⟩ := heatedPinning ht
  refine ⟨L,hL,fun b m hm => ?_⟩
  rw [show 128*m = 4*(32*m) by omega]
  exact (h b (Length.in_band b.property).1.le b.property.2 _ (by omega)).1

variable {b : Length.Band}

theorem updates (hn : 1 ≤ n) (o : Site) :
    Updates b (move o (box (2*n))) (reference b n o) := by
  have h : neighborhood (move o (box (2*n))) ⊆ move o (box (128*n)) :=
    (Prediction.surround o _).trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  exact LayerBridge.Surface.updates_iff.mpr (integral_resample_of_interior b
    ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors (Finset.Subset.refl _)).trans h) 0 XY.aligned)

theorem free_integral (b : Length.Band) {V : Finset Site} {f : SpinConfiguration 2 → ℝ}
    (hc : Continuous f) (hl : DependsOn f (V : Set Site)) :
    (∫ σ, f σ ∂(XY.freeLaw b V).toMeasure) =
      ∫ σ, f σ ∂(volumeLaw b V 0 (exterior 0)).toMeasure := by
  let X : C(SpinConfiguration 2, ℝ) := ⟨f,hc⟩
  refine (integral_volumeLaw b V 0 XY.aligned X).trans
    (Eq.trans ?_ (integral_volumeLaw b V 0 (exterior 0) X).symm)
  apply congrArg (finiteExpectation _ _ _)
  funext y
  apply hl
  intro x hx
  simp [fillRegion,show x ∈ V from hx]

theorem product (hm : 1 ≤ m) (hn : 3*m ≤ n) (hC : 0 < C) (h : CostBound b C)
    (o : Site) (c : Color) (F : Group n m c → SpinConfiguration 2 → ℝ)
    (hf : ∀ i, Continuous (F i)) (hp : ∀ i σ, 0 ≤ F i σ)
    (hl : ∀ i, DependsOn (F i) (move (center o i.val) (box (32*m)) : Set Site)) :
    (∫ σ, ∏ i, F i σ ∂(reference b n o).toMeasure) ≤
      C ^ Fintype.card (Group n m c) *
        ∏ i, ∫ σ, F i σ ∂(reference b m (center o i.val)).toMeasure := by
  let g := family hm hn o c
  have ho : o ∈ move o (box (128*n)) :=
    Prediction.gap_le.mp ((Prediction.gap_self _).le.trans (Nat.zero_le _))
  have ht := g.estimate (Length.in_band b.property).1.le ⟨o,ho⟩ (C := fun _ => C)
    (fun _ => hC) (fun _ => (h m hm).move_by _) hf hp hl
  have hc : Continuous (fun σ => ∏ i, F i σ) := continuous_finsetProd _ fun i _ => hf i
  have he (i) : DependsOn (F i) (move (center o i.val) (box (128*m)) : Set Site) :=
    (hl i).mono (Finset.coe_subset.mpr (g.observed i))
  have hd : DependsOn (fun σ => ∏ i, F i σ) (move o (box (128*n)) : Set Site) :=
    fun _ _ e => Finset.prod_congr rfl fun i _ =>
      he i fun x hx => e x (g.contains i hx)
  rw [reference,free_integral b hc hd]
  simp only [reference,fun i => free_integral b (hf i) (he i)]
  simpa only [Finset.prod_const,Finset.card_univ] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
end
