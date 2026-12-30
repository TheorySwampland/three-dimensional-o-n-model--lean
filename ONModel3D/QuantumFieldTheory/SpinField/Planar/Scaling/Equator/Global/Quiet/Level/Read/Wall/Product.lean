module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Deletion

/-! Simultaneous comparison with free cubes of possibly different
radii. Each function is specified in its own centred coordinates,
and depends only on spins in the inner quarter of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Prior.Volume (Config)
open Plane (sample)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
  (Cost Family cost_inner shifted_integral origin_mem moved_inside cube_disjoint)
open Window.Ramp.Budget.Trial.Relay.Collar (switch_exterior)

variable {I : Type} [Fintype I] {r m : ℕ} {B C : ℝ}

/-- The same deletion price applies at every radius at least two. -/
structure Price (C : ℝ) : Prop where
  pos : 0 < C
  wall : ∀ r : ℕ, 2 ≤ r → Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C

theorem price : ∃ C, Price C := by
  obtain ⟨C,hC,h⟩ := cost_inner Current.bounded_twist
  exact ⟨C,hC,h⟩

structure Local (r : ℕ) (f : Config → ℝ) (B : ℝ) : Prop where
  radius : 2 ≤ r
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  region : DependsOn f (box r : Set Site)
  bound : (∫ x, f x ∂(sample (4*r)).toMeasure) ≤ B

theorem Local.shifted {f : Config → ℝ} (h : Local r f B) (c : Site) :
    DependsOn (fun x => f (shift c x)) (move c (box r) : Set Site) :=
  fun _ _ he => h.region fun i hi => he _ ((mem_move c i).mpr hi)

theorem Local.cost {f : Config → ℝ} (h : Local r f B) (c : Site) :
    (∫ x, f (shift c x) ∂(volumeLaw betaChi (move c (box (4*r))) 0 (exterior 0)).toMeasure) ≤ B := by
  rw [shifted_integral h.continuous.measurable,switch_exterior h.continuous
    (h.region.mono (coe_subset.mpr (Critical.Cut.box_subset (by omega : r ≤ 4*r)))) _ XY.aligned]
  exact h.bound

/-- Only disjointness of the large cubes is needed. -/
theorem Price.product (h : Price C) {c : I → Site} {r : I → ℕ} {f : I → Config → ℝ}
    (hf : ∀ i, Local (r i) (f i) B)
    (hin : ∀ i, move (c i) (box (4*r i)) ⊆ box m)
    (hd : Pairwise fun i j => Disjoint (move (c i) (box (4*r i))) (move (c j) (box (4*r j)))) :
    (∫ x, ∏ i, f i (shift (c i) x) ∂(sample m).toMeasure) ≤ (C*B)^Fintype.card I := by
  let S := fun i => move (c i) (box (r i))
  let F := fun i x => f i (shift (c i) x)
  have hr (i : I) : 0 < r i := lt_of_lt_of_le (by decide : 0 < 2) (hf i).radius
  have hs (i : I) : S i ⊆ move (c i) (box (4*r i)) :=
    map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  have hj : Family (box m) (fun i => move (c i) (box (4*r i))) S
      (fun i => move (c i) (cubeWall (4*r i))) :=
    ⟨hin,hd,hs,fun _ => map_subset_map.mpr sdiff_subset,
      fun i => (Finset.disjoint_map _).mpr (cube_disjoint (hr i)),
      fun i => inter_subset_left.trans (moved_inside _ (by have := hr i; omega))⟩
  have hc (i) : Continuous (F i) := (hf i).continuous.comp (continuous_shift _)
  have hp (i) (x) : 0 ≤ F i x := (hf i).nonneg _
  have ht := hj.estimate betaChi_pos.le ⟨0,origin_mem m⟩ (C := fun _ => C) (fun _ => h.pos)
    (fun i => (h.wall _ (hf i).radius).move_by (c i)) hc hp (fun i => (hf i).shifted (c i))
  have hu : DependsOn (fun x => ∏ i, F i x) (box m : Set Site) :=
    fun _ _ he => prod_congr rfl fun i _ => (hf i).shifted (c i) fun j hj =>
      he j (hin i (hs i hj))
  rw [switch_exterior (continuous_finsetProd _ fun i _ => hc i) hu _ XY.aligned] at ht
  refine ht.trans ?_
  rw [prod_const,card_univ,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.pos.le _)
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun i _ => integral_nonneg (hp i)) (fun i _ => (hf i).cost _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
