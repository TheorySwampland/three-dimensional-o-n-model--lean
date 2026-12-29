module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-! Pinning costs for the six-arm comparison, with one constant for all
couplings below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {β : ℝ}

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

variable {n p : ℕ} {A : ℝ}

structure Costs (β : ℝ) (n p : ℕ) (A : ℝ) : Prop where
  positive : 0 < A
  bound : ∀ D S T : Finset Site, S ⊆ box n →
    (∀ x ∈ S, ∀ y ∈ T, y - x ∉ box p) → Cost β D S T A

theorem costs (ht : Current.BoundedTwist) (d : ℕ) :
    ∃ A : ℝ, ∀ {n p : ℕ}, 5 ≤ p → n ≤ d * p →
      ∀ β : ℝ, Coupling β → Costs β n p A := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_ratio ht (Nat.cast_nonneg d)
  refine ⟨Real.exp (2 * C), fun {n p} hp hn β _ => ⟨Real.exp_pos _, ?_⟩⟩
  intro D S T hs hu
  have hc := h p (by exact_mod_cast hp) 0 D S T
    (fun x hx => by rw [sub_zero]; exact (mem_box_norm.mp (hs hx)).trans (by exact_mod_cast hn))
    (fun x hx y hy => (lt_of_not_ge (fun h' => hu x hx y hy (mem_box_norm.mpr h'))).le)
  refine hc.cost_le (Finset.disjoint_left.mpr fun x hx hy => hu x hx x hy ?_)
    (coupling_pos β).le (coupling_le β)
  simp [mem_box_norm]

theorem Costs.section (hc : Costs β n p A) (h : u + b ≤ n)
    (hd : b + p < d ∨ e + p < a) (D : Finset Site) (i : Arm) :
    Cost β D (slab u a b i) (slab u d e i) A := by
  refine hc.bound _ _ _ (slab_box.trans (Cut.box_subset h)) fun x hx y hy hz => ?_
  rw [mem_slab] at hx hy
  have h' := coord_bounds i hz
  rw [coord_sub] at h'
  omega

theorem Costs.central (hc : Costs β n p A) (hs : 0 < s) (hsn : s ≤ n) (hps : p ≤ s) :
    Cost β (box (4 * s)) (box s) (cubeWall (4 * s)) A := by
  refine hc.bound _ _ _ (Cut.box_subset hsn) fun x hx y hy hz => ?_
  apply (Finset.mem_sdiff.mp hy).2
  rw [mem_box_norm]
  have ha := norm_add_le (y - x) x
  rw [sub_add_cancel] at ha
  refine ha.trans ((add_le_add (mem_box_norm.mp hz) (mem_box_norm.mp hx)).trans ?_)
  exact_mod_cast (show p + s ≤ 4 * s - 1 by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
