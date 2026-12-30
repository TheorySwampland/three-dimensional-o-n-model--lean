module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Adjustment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor

/-! Read a given thermal law on reciprocal meshes without changing the magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology

/-- A realization in which each unit cell has reciprocal integral width. -/
structure Sequence (S : LatticeFamily) (Q : FieldLaw 2) where
  n : ℕ → ℕ
  b : ℕ → Length.Band
  z : ℕ → Spacing
  lattice : ∀ i, 0 < n i
  real : Realization S b (mesh ∘ n) z Q

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}

theorem sequence (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hQ : Q ∈ family S) : Nonempty (Sequence S Q) := by
  obtain ⟨b,a,z,h⟩ := hQ
  let n := meshRadius ∘ a
  have hn (i : ℕ) : 0 < n i := meshRadius_pos _
  have ht : Tendsto (fun i => (mesh (n i)).val / (a i).val) atTop (𝓝 1) := by
    have ht := (distance_limit h.fine zero_lt_one).inv₀ one_ne_zero
    rw [inv_one] at ht
    refine ht.congr' ?_
    filter_upwards [Tendsto.eventually_le_const zero_lt_one h.fine] with i hi
    rw [mesh_val (hn i),distance,one_mul,mul_inv,div_eq_mul_inv,mul_comm]
    simp only [n,Function.comp_apply,meshRadius_eq_floor hi]
  obtain ⟨k,_,hk⟩ := h.change_mesh (d := mesh ∘ n) hS hg hη hc ht
  exact ⟨n ∘ k,b ∘ k,z ∘ k,fun i => hn (k i),hk⟩

namespace Sequence

variable (r : Sequence S Q)

theorem radius (i : ℕ) : meshRadius (mesh (r.n i)) = r.n i := by
  simp only [meshRadius,mesh_val (r.lattice i),inv_inv,Nat.floor_natCast,
    max_eq_right (show 1 ≤ r.n i from r.lattice i)]

theorem fine : Tendsto r.n atTop atTop :=
  (meshRadius_tendsto r.real.fine).congr fun i => r.radius i

theorem mass : Tendsto (fun i => (r.n i : ℝ) * Thermal.m (r.b i)) atTop (𝓝 0) := by
  refine r.real.mass.congr fun i => ?_
  rw [Function.comp_apply,mesh_val (r.lattice i),inv_inv]

theorem unit_bound (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ᶠ i in atTop,
      (r.z i).val ^ 2 ≤ B * (varianceUnit (XY.freeState (r.b i))
        (Length.input (r.b i)).positive.twoPoint_nonneg (mesh (r.n i))).val ^ 2 := by
  obtain ⟨B,hB,hb⟩ := hg.bound hη hc S
  exact ⟨B,hB,(hb _ _ _ _ r.real).mono fun i hi => hi.choose_spec⟩

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
