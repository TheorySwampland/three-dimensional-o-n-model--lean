module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Algebra

/-!
# The angular energy of the doubled box

The two internal energies have the same orientation after reversing
the reflected vertical edges. The remaining edges give one scalar
product across the plane per vertex on the face.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology



def siteWeight (Λ : Finset Site) :=
  graphWeight (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)

theorem continuous_siteWeight (Λ : Finset Site) : Continuous (siteWeight Λ) :=
  continuous_graphWeight _ _ _

def energy (Λ : Finset Site) (f : Site → Circle) : ℝ :=
  ∑ e ∈ internalBonds Λ, betaChi * XY.re (f e.1 / f (target e))

theorem kept_eq {Λ Ω : Finset Site} (h : Λ ⊆ Ω) (f : Site → Circle) :
    graphWeight (Angle.start Ω) (Angle.stop Ω) (Hole.kept Ω Λ) (fun i => f i.val) =
      Real.exp (energy Λ f) := by
  rw [graphWeight, energy]
  apply congrArg Real.exp
  let F (e : LatticeBond) :=
    (if e ∈ internalBonds Λ then betaChi else 0) * XY.re (f e.1 / f (target e))
  trans ∑ e ∈ internalBonds Ω, F e
  · conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro e _
    change (if e.val.1 ∈ Λ ∧ target e.val ∈ Λ then betaChi else 0) * _ = F e.val
    simp only [F, mem_internal]
    rfl
  · rw [← Finset.sum_subset (internal_mono h) (f := F)
        (fun e _ hg => by unfold F; rw [ite_eq_right hg, zero_mul])]
    exact Finset.sum_congr rfl fun e he => by unfold F; rw [ite_eq_left he]

theorem siteWeight_eq (Λ : Finset Site) (f : Site → Circle) :
    siteWeight Λ (fun i => f i.val) = Real.exp (energy Λ f) := by
  simpa only [Hole.kept_full, siteWeight] using kept_eq (Finset.Subset.refl Λ) f

namespace Half

variable (D : Half)

theorem right_energy (f : Site → Circle) :
    energy D.right f = energy D.left (f ∘ D.flip) := by
  refine Finset.sum_bij (fun e _ => D.reverse e)
    (fun _ he => D.reverse_mem.mpr he)
    (fun _ _ _ _ h => Function.Involutive.injective D.reverse_reverse h) ?_ ?_
  · intro e he
    exact ⟨D.reverse e, D.reverse_mem.mp (by rw [D.reverse_reverse]; exact he), D.reverse_reverse e⟩
  · intro e _
    rw [D.reverse_target]
    by_cases h : e.2 = 2 <;> simp only [reverse, h, ite_true, ite_false, Function.comp_apply,
      flip_flip, XY.real_div, mul_comm]

theorem crossing_energy (f : Site → Circle) :
    (∑ e ∈ D.crossing, betaChi * XY.re (f e.1 / f (target e))) =
    seam (region D.left D.face) betaChi
      ((fun i => f i.val), (fun i => f (D.flip i.val))) := by
  rw [crossing, Finset.sum_image (by
    exact (show Function.Injective (fun x : Site => (x, (2 : Fin 3))) from
      fun _ _ h => (Prod.mk.inj h).1).injOn), seam, Finset.mul_sum]
  refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩)
    (fun _ hx => mem_region.mpr hx) (fun _ _ _ _ h => congrArg Subtype.val h) ?_ ?_
  · intro i hi
    exact ⟨_, mem_region.mp hi, rfl⟩
  · intro x hx
    rw [D.flip_face hx]

theorem full_energy (f : Site → Circle) :
    energy D.full f = energy D.left f + energy D.left (f ∘ D.flip) +
      seam (region D.left D.face) betaChi
        ((fun i => f i.val), (fun i => f (D.flip i.val))) := by
  rw [← D.right_energy, ← D.crossing_energy, energy, D.internal_split,
    Finset.sum_union D.disjoint_crossing, Finset.sum_union D.disjoint_internal]
  rfl

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
