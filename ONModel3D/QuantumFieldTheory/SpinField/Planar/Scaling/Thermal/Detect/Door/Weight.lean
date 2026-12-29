module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Lattice
import Mathlib.Tactic.FieldSimp

/-! The deletion factor cancels exactly the original weight on its bonds,
at an arbitrary coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open StatisticalMechanics.LayerBridge LayerBridge.Twist
open XY.Current (internalBonds mem_internal)

variable {β : ℝ}

variable {Ω A B : Finset Site} {D E G : Finset LatticeBond}

def total (β : ℝ) (o : ↥Ω) (D : Finset LatticeBond) : ℝ :=
  ∫ z, Tube.weight β o D z ∂XY.product ↥Ω

theorem total_pos (o : ↥Ω) (D : Finset LatticeBond) : 0 < total β o D :=
  Twist.total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)

theorem total_eq (o : ↥Ω) (D : Finset LatticeBond) :
    total β o D = XY.partition (edgeCharge (first o) (last o)) (Tube.coupling β Ω D) 1 := by
  rw [total, Tube.weight, graphWeight_eq]
  rfl

theorem coupling_sdiff (Ω : Finset Site) (h : D ⊆ G) :
    Tube.coupling β Ω (G \ D) =
      Tube.coupling β Ω G - Tube.coupling β Ω D := by
  funext e
  by_cases he : e.val ∈ D
  · simp [Tube.coupling, he, h he]
  · simp [Tube.coupling, he]

theorem weight_sdiff (o : ↥Ω) (h : D ⊆ G) (z : ↥Ω → Circle) :
    Tube.weight β o D z * Tube.weight β o (G \ D) z =
      Tube.weight β o G z := by
  rw [Tube.weight, Tube.weight, Tube.weight, ← graphWeight_add, coupling_sdiff Ω h,
    add_sub_cancel]

theorem weight_depends (o : ↥Ω) (hD : D ⊆ internalBonds Ω)
    (h : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A) (z w : ↥Ω → Circle)
    (he : ∀ i ∈ region Ω A, z i = w i) :
    Tube.weight β o D z = Tube.weight β o D w := by
  apply graphWeight_congr
  intro e hn
  have hd : e.val ∈ D := of_not_not fun hh => hn (ite_eq_right hh)
  obtain ⟨hs, ht⟩ := mem_internal.mp (hD hd)
  exact ⟨he _ (by simp only [mem_region, first, index, dite_eq_left hs]; exact (h _ hd).1),
    he _ (by simp only [mem_region, last, index, dite_eq_left ht]; exact (h _ hd).2)⟩

theorem sample_tilt (o : ↥Ω) (hD : D ⊆ internalBonds Ω) (z : ↥Ω → Circle) :
    sample Ω (tilt β D) z * Tube.weight β o D z = 1 := by
  obtain ⟨σ, rfl⟩ := (XY.points ↥Ω).surjective z
  rw [sample, Homeomorph.symm_apply_apply, tilt, bondTilt_apply, Tube.weight, graphWeight,
    ← Real.exp_add]
  refine Eq.trans (congrArg Real.exp (neg_add_eq_zero.mpr ?_)) Real.exp_zero
  rw [← Finset.sum_coe_sort D]
  let f : ↥D ↪ ↥(incidentBonds Ω) :=
    ⟨fun e => ⟨e.val, XY.Current.internal_subset (hD e.property)⟩,
      fun _ _ he => Subtype.ext (congrArg (Subtype.val : ↥(incidentBonds Ω) → LatticeBond) he)⟩
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro e he
    have hn : e.val ∉ D := fun h => he ⟨⟨e.val, h⟩, rfl⟩
    rw [Tube.coupling, ite_eq_right hn, zero_mul]
  · intro e
    obtain ⟨ha, hb⟩ := mem_internal.mp (hD e.property)
    simp only [Tube.coupling, show (f e).val = e.val from rfl, ite_eq_left e.property,
      bondValue_apply, fillRegion, dite_eq_left ha, dite_eq_left hb, XY.inner_eq,
      first, last, index]
    rfl

theorem sample_cut (o : ↥Ω) (hD : D ⊆ internalBonds Ω) (z : ↥Ω → Circle) :
    sample Ω (tilt β D) z * induced β o Ω z =
      Tube.weight β o (internalBonds Ω \ D) z := by
  rw [← Tube.weight_internal, ← weight_sdiff o hD, ← mul_assoc, sample_tilt o hD, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
