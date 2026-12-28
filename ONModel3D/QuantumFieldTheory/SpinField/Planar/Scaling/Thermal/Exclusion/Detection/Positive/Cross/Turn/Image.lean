module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Positive

/-! Partial action on the radial space. An image is required only
for those vectors for which the original lattice establishes one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (PositivePlane Order)
open Block (norm_limit project_wave)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {A : Frame P l}
  {x y z w : P.E} {a b : Circle} {χ : P.Charge}

def Image (A : Frame P l) (a : Circle) (x y : P.E) : Prop :=
  Tendsto (fun i => dist (act a (A.lift i x)) (A.lift i y)) l (𝓝 0)

namespace Image

theorem one (A : Frame P l) (x : P.E) : Image A 1 x x := by
  simp only [Image,act_one,dist_self,tendsto_const_nhds]

theorem reverse (h : Image A a x y) : Image A a⁻¹ y x := by
  refine Tendsto.congr (fun i => ?_) h
  rw [dist_comm,← (act a⁻¹).isometry.dist_eq,act_mul,inv_mul_cancel,act_one]

theorem mul (h : Image A a x y) (k : Image A b y z) : Image A (b*a) x z := by
  have ht := Tendsto.add h k
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [← act_mul]
  exact (dist_triangle _ (act b (A.lift i y)) _).trans
    (add_le_add ((act b).isometry.dist_eq _ _).le le_rfl)

theorem smul (h : Image A a x y) (c : ℝ) : Image A a (c • x) (c • y) := by
  have ht := Tendsto.const_mul ‖c‖ h
  rw [mul_zero] at ht
  simpa only [Image,map_smul,dist_smul₀] using ht

theorem sub (h : Image A a x y) (k : Image A a z w) : Image A a (x-z) (y-w) := by
  simpa only [Image,map_sub] using Block.sub_near h k

variable [l.NeBot]

theorem norm (h : Image A a x y) : ‖y‖ = ‖x‖ := by
  have ht := norm_limit h
  simp only [LinearIsometry.norm_map] at ht
  exact tendsto_nhds_unique ht (A.norm _)

theorem unique (h : Image A a x y) (k : Image A a x z) : y = z := by
  have ht := (h.sub k).norm
  rwa [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at ht

theorem positive (h : Image A a x y) (hp : PositivePlane A) (ho : Order P χ)
    (hx : x ∈ P.positive) : y ∈ P.positive := by
  obtain ⟨V,hv,he⟩ := hp _ hx
  have ht := he.add h
  rw [zero_add] at ht
  have hu : Tendsto (fun i => dist (act a (V i)) (A.lift i y)) l (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
    simpa only [(act a).isometry.dist_eq] using
      dist_triangle (act a (V i)) (act a (A.lift i x)) (A.lift i y)
  exact Disk.Cone.positive hp ho (project_wave hu)
    ((norm_limit hu).eventually_le_const (lt_add_one _)) (hv.mono fun _ hi => act_pos a hi)

end Image

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
